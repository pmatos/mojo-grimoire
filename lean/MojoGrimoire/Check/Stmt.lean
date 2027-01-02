import MojoGrimoire.Check.DictVisits
import MojoGrimoire.Check.ErrorEdge
import MojoGrimoire.Check.Values

/-!
The checking of statements. `MojoGrimoire.Check.Block` checks the blocks
themselves, and `MojoGrimoire.Check.Exit` says where variables end, how
the branches of an `if` join and what a loop's body must leave.

A block is a scope: the variables it declares end with it. A declaration
may not reuse the name of a variable in scope, so no variable hides
another, though sibling blocks may reuse a name; the parser renames one
that shadows a variable of an enclosing block (`unshadow`, #1017); a variable named `print`
hides it, and printing is then a call of the variable (#176); inference
makes it a call of the method when its struct type declares `__call__`
(#191). With no variable of that name in scope, inference makes it a call
of the program's own struct or function named `print`, which this checks
as any other call (#244). When inference could not
find a declaration's type, the checker checks its initializer before it
rejects the declaration, so that the initializer's own error is reported,
as the compiler does (#123). A declared type in which a variable hides a
name is `valueAsType`, before any other error of the declaration (#193).

Assigning to a part destroys its old value, so the same holds for the
part as for a variable that ends (`cannotEnd`), and a part moved out may
not be assigned whole while it still holds a refilled field. Assigning
through a reference, or to an element, needs the old value initialized,
with no field moved out.

Returning a variable that the function owns moves it out, as Mojo does; any
other place is copied, implicitly. A literal with no list or array expected
that initializes a declared variable, a place assigned to or a function's
result fits no initializer of its type (#46), nor, where an `Int` is
expected, does one of any length but 1 (#153, #154). A function that returns a reference
returns a location within its own origin, as `withinOrigin` decides.

A function that returns nothing may return a value of type `None`, such as
`return f()` of a function `f` that returns nothing: the compiler converts
the value to `None`, and any other type is `typeMismatch`, after the
value's own errors (#207). A bare `return` gives `None`, which a function
whose result is not `None` converts to its result type, so that is
`typeMismatch` too (#446). A list literal fits no initializer of `None`,
as for a declared variable (`checkInitValue`, #438). `return e` in an
`__init__` initializes its `self` with `e`, as the compiler does: the
value is checked as the value of an assignment to `self`, of the struct's
type, so the compiler's conversion and initializer diagnoses are
`typeMismatch`, `noMatchingInit` and the copy's own (#437).

An assignment to a name of a declaration that no variable in scope hides is
`immutablePlace` before the value, as for a name of the standard library's
prelude, `len = 5` or `len += 1`, and for one of the program's own structs
or functions, `P = 5` and `f = 5` (#411, #431); for a name of
`valueFirstPreludeNames`, and for a name that nothing declares, the errors of
the value come first, but in an augmented assignment (`checkAlone`, #890, #942,
#1512). So is an assignment to a
subscript of a prelude name, such as `len[0] = 5`, once each index
expression's own error is reported and before the index's misfit
(`rejectSubscriptTarget`).

An assignment changes its place as a whole. Into a subscript of a struct
that declares `__setitem__` but not `__getitem__`, it is `missingMethod`,
before any error of the place but its receiver's (#296). It checks the
indices of its place before its value, as the compiler does, so the value
sees what an index moves out or changes; an index's error of a later
pass than typing comes in that pass's phase, after the value's errors of
earlier passes (#280, #96 part 7). That the place may be changed is checked once its
indices are typed, before the value, as the compiler does (#174). Into the
element of an `Int`,
it locates the `Int` before it evaluates the value, as `__setitem__` takes
it as `self`, so the value may not invalidate that location, and reads
the index, an argument of `__setitem__`, once the value is evaluated, so
the value may not invalidate a place the index is read from (#127), nor
one that the index of an `Int` holding it is read from (#1582). `p op= e`
is checked as `p = p op e`, with the indices of `p` that run a call saved
before (`bindTarget`, #1538). A loop whose body can reach
its end and leaves a part moved out, a part that may hold a value, a
touched part, a piece or an invalidated reference that the state before
the loop lacks is checked once more from the state before it with those
added, since the next iteration starts so; the state after the loop has
them too. The changes recorded for operands start afresh with each
statement.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Checks a local declaration's name, type and optional initializer before
introducing its slot. A type that names no type of the program is rejected
first; then errors in the initializer take their ordinary place among the
duplicate-name and invalid-type diagnostics. -/
def checkDeclInput (prog : Program) (x : Name) (t : Ty) (init : Option Expr) : CheckM Unit := do
  rejectTypeName prog t
  if openElements t then throw (CheckError.typeMismatch (.struct "AnyType") t)
  if init.isNone && (t == .unknown || leavesOrigin t) then throw (CheckError.invalidType t)
  -- A constant and an argument in brackets are checked as variables of such a name.
  if let some e := init then
    if x.startsWith "check__" && takesReference t then return ← checkConstantFunction prog t e (checkExpr prog e)
  if (← get).vars.any (·.name == x) then
    let own := match init with
      | some e@(.list ..) => if declarableTy prog t then checkInitValue prog t e (checkExpr prog e)
          else valueOwn prog e
      | some e@(.funRef _) => discard (checkExpr prog e)
      | some e => valueOwn prog e
      | none => pure ()
    -- A method of a value is an error only once a variable keeps it.
    let named (err : CheckError) : CheckM Unit := unless err matches .unsupportedBoundMethod _ do throw err
    typedFirst (tryCatch own named) (throw (CheckError.duplicate x))
  -- What elaboration holds a pointer in, and the library a value, may have a type that no program can write.
  unless declarableTy prog t (x.startsWith "check__" || x == "$value") || x.startsWith "%" && isPointer t do
    if let (.unknown, some e) := (t, init) then let _ ← checkExpr prog e
    throw (typeError prog t)
  if let some e := init then
    checkInitValue prog t e (checkExpr prog e)
    -- The type of a pointer names places, each of which the declaration uses. The
    -- explicit form may end one of them in the initializer, after that use.
    if holdsPointer t && !(e matches .withDrops ..) then requireTargets t false
  -- No argument of the initializer gives an origin parameter of the struct.
  if t matches .struct _ && leavesOrigin t then throw (.noMatchingInit t)

/-- Checks the typed discard `_: t = e`, also written `var _: t = e`, or
`_: t` with no value, which binds nothing (#401, #756). The type is checked
as a declaration's, and the value converted to it, but checked by
reference, as `_ = e` is, so that a place is neither copied nor moved. A
bare `var _` reads the discard pattern: `unknownVariable`. -/
def checkDiscardDecl (prog : Program) (t : Ty) : Option Expr → CheckM Unit
  | none => do
    if t == .unknown then throw (CheckError.unknownVariable "_")
    rejectTypeName prog t
    unless declarableTy prog t do throw (typeError prog t)
  | some e => do
    rejectTypeName prog t
    unless declarableTy prog t do throw (typeError prog t)
    checkInitValue prog t e (checkExprAs prog true e)

/-- Checks the declaration of the variable `x`, of the type `t`, with an
optional initializer, and introduces its slot. A value from `$rangeNext`, or from
`$takeFirst` of a list that is no field of a `union` (`isHeldField`),
is the binding of one iteration of a `for` (#1029), and the current error may be
missing (`State.holding`, #1918). The name of a type is no value of a variable
(`typeAsValue`), nor is an origin with parameters (`isOriginGenerator`), nor a function that lacks
its parameters (`openFunction?`). -/
def checkDecl (prog : Program) (x : Name) (t : Ty) (init : Option Expr) : CheckM Unit := do
  if let some e := openMember? t then throw e
  if let some f := openFunction? t then throw (.arityMismatch f 1 0)
  if isTypeValueTy t then throw (if isOriginGenerator t then .notMaterializable t else .typeAsValue x)
  checkDeclInput prog x t init
  let us := if init.isSome then [] else [[]]
  let hs := if init.isSome then [[]] else []
  let access := match init with
    | some (.call rangeNext _) | some (.withDrops (.call rangeNext _) _ _ _) => Access.iteration
    | some (.method p "$takeFirst" _) | some (.withDrops (.method p "$takeFirst" _) _ _ _) =>
      match p with
      | .field _ f => if isHeldField f then .owned else .iteration
      | _ => .iteration
    | _ => .owned
  let access ← match init with
    | some e => if iteratorArray t then iteratorArrayAccess t e else pure access
    | none => pure access
  let caught := init matches some (.call "$caught" _)
  modify fun s =>
    let s := { s with vars := ⟨x, t, access, us, [], hs, [], []⟩ :: s.vars }
    if caught then s.holding else s

/-- Whether `e` is a list literal whose element type is not known yet: a
value that no initializer of a struct takes. -/
def listUnknown : Expr → Bool
  | .list .unknown _ => true
  | _ => false

/-- Checks the assignment of the value `e` to the place `p`. An
initializer's `return e` is checked as the assignment of `e` to its
`self` (#437): the compiler converts the value to the struct's type and
destroys the old `self`, so the same place and value checks apply. -/
def checkAssign (prog : Program) (p : Place) (e : Expr) : CheckM Unit := do
  if let .var x := p then
    if declarationTarget prog x then
      if (← findVar x).isNone then rejectDeclaration prog x e
    -- The errors of the value come before a name that nothing declares.
    else if (← findVar x).isNone && !augmentsSelf x e then checkAlone prog e
  if literalTarget p e then
    checkAlone prog e
    throw (.immutablePlace p)
  rejectSubscriptTarget prog p
  let value := checkExprAs prog false e false (some p)
  rejectSetterOnly prog p
  if let some g ← valueSubscript prog p then
    return ← assignGetter prog p g fun t => checkInitValue prog t e value
  if let some base ← rangeIndexBase prog p then
    -- A lane setter types the value before it requires a mutable
    -- receiver. A direct range subscript has no setter at all.
    return ← rejectAfter (do
      checkIndices prog p
      if base.isNum then checkInitValue prog base e value) (.immutablePlace p)
  let k ← mark
  checkIndices prog (← bareIntElemIndices prog p)
  let located ← mark
  if let .field q m := p then
    if (← operandTy prog (.place q)).any (fixedMember prog · m) then throw (.immutablePlace p)
  if let .var x := p then
    let v ← lookup x
    -- The type of a view that a loop holds says what it shows.
    if isView v.ty && v.access != .owned then return ← assignView prog v e
    if let (true, .alias os ..) := (isIterator v.ty, v.access) then
      -- Rebinding changes the iterator snapshot, never the source list.
      -- Both direction and origin are part of the iterator type.
      let t ← checkExprAs prog true e
      expect v.ty t
      unless (← locOf prog e).map (·.1) == some os do throw (.typeMismatch v.ty t)
      setVar { v with uninit := [], moved := [] }
      return
  else unless ← throughGetter prog p do let _ ← placeTy prog p
  requireMutable p
  if listUnknown e || (wrongIntLiteral e).isSome then
    checkInitValue prog (← placeTy prog p) e value
  else
    convertLiteral prog (← placeTy prog p) e
    withStanding (standingLiteral e) <| typedFirst (valueOwn prog e) <| copyLast do
      let t ← tryCatch value fun err => do
        if err matches .implicitCopy _ && e matches .call .. | .method .. then
          expect (← placeTy prog p) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
        throw err
      let wanted ← placeTy prog p
      unless wanted == t || converts t wanted do throw (misfitOf e wanted t)
      convertPointer prog wanted e
  if let .iteratorArray os := (← lookup (splitPlace p).1).access then
    let vars := (← get).vars
    if (iteratorSources e).any fun q => iteratorOrigins vars q != os then
      let t ← placeTy prog p
      throw (.typeMismatch t t)
  checkConstructed prog p e
  requireUnchanged prog p located
  if let .index q _ := p then
    if (← placeTy prog q).isNum then
      requireUnchanged prog q k
      let is ← intElemIndices prog p
      recheckLocs prog (← is.mapM fun i => do
        pure ((← lateLocs prog i).filter fun q => !dropCovered i q && !dropCovered e q, k))
      is.forM fun i => if i matches .withDrops (.call ..) .. then checkGetterLoad prog none [] i else pure ()
  changePlace prog p
  let (x, path) := splitPlace p
  let v ← lookup x
  if splitPlace.indexed p || v.access matches .alias .. then
    let s ← get
    let _ ← readPlace prog p
    set s
    return
  checkPartEnd prog v path
  let uninit := initPart prog v.uninit v.ty path
  let outside (us : List Path) := us.filter (!path.isPrefixOf ·)
  let pieces := union (outside v.pieces) ((above path v.uninit).flatMap (piecesTo · path))
  let whole := v.access == .constructing && v.name == "self" && !v.moved.contains [] && uninit.isEmpty
  setVar { v with uninit, moved := outside v.moved, held := uninitialize v.held path,
                  touched := union (outside v.touched) (above path v.held),
                  pieces := if whole then pieces.filter (!·.isEmpty) else pieces }
  if holdsPointer v.ty then modify fun s => { s with stale := s.stale.erase x }

/-- Checks the statement `s` of the function `sig`, whose name, result type
and origin a `return` is checked against, when it holds no block: an `if`
and a loop are checked by `MojoGrimoire.Check.checkStmt`. An expression
statement that returns a reference through one bound to a temporary
(`tempOrigin`) is `notAPlace`, as the binding was before #80: elaboration
would destroy its value twice (#379). A `ref` in a pattern gives a reference that
only reads, whatever the tuple is (`patternPart`, #1600). -/
def checkSimple (prog : Program) (sig : FunDecl) : Stmt → CheckM Unit
  | .pass => pure ()
  | .decl x t init => if x == "_" then checkDiscardDecl prog t init else checkDecl prog x t init
  | .refDecl x e => do
    if (← get).vars.any (·.name == x) then
      typedFirst (valueOwn prog e) (throw (CheckError.duplicate x))
    -- A t-string holds its values, and the name of a type is none.
    if let .call f [] := e then if x.startsWith "$part" then if let some t := typeValue? f then throw (.typeAsValue t)
    -- A value is no place that a loop can assign to.
    let (t, origins, m) ← if x.startsWith placeName then
      try refTarget prog sig.name e catch
        | .escapingReference _ | .notAReference | .notAList (.struct _) => throw (.immutablePlace (.var x))
        | error => throw error
      else refTarget prog sig.name e
    if ← (pure (x.startsWith placeName) <&&> tempOrigin prog false e) then throw (.immutablePlace (.var x))
    if let .method q "__getitem__" [] := e then requireTargets (← placeTy prog q) (x.startsWith "$")
    if let .method q g [] := e then
      if ["$iterate", "$reverse"].contains g && (← mayChange q) then changePlace prog q
      -- A loop over a view that a place holds begins with a call.
      if g == "__iter__" && x.startsWith "$items" then reachThrough prog (← placeTy prog q) (.place q)
    startVisit prog x e
    bindReference prog x e t origins (m && !patternPart e)
  | .assign p e => checkAssign prog p e
  | .expr e => match e with
    | .place p => do
      checkIndices prog p
      let _ ← placeTy prog p
      locateReads prog p
    | .transfer p => do
      requireOwnOrigin prog p (typePlace prog p)
      checkIndices prog p
      unless ← fieldOfValue prog p do discard (requireTransferable prog p)
    | e => do
      checkSetter prog e
      let dead := (← deadCall prog e).isSome
      let _ ← if dead then locateResult prog e else checkExprAs prog true e
      if ← tempOrigin prog false e then throw (CheckError.notAPlace (calleeOf e))
  | .discard (.call "$falls" []) => flowThrowAt .ends .guardFallsThrough
  | .discard (.call "$partly" [.place p]) => flowThrowAt .ends (.partiallyDestroyed (splitPlace p).1)
  | .discard e => do
    let _ ← checkExprAs prog true e
    deadValue prog e
  | .print args => do
    rejectCalledVar prog "print" (typeArgs prog args)
    rejectRaisingHole prog args
    operation (deferMatch? (some fun _ => pure ())
        ((args.forM fun e => unless unsettled e do argOwn prog e) *> checkPointerAccess prog args)
      (args.attach.zipIdx.mapM fun (⟨e, _⟩, i) => do
        if isBetween args i then checkBetween prog e else checkPrintArg prog e (isHole args i)
        mark))
      (finishText prog false args)
    recordPrint
  | .ret value => do
    match value, sig.origin with
    | none, os => do
      unless sig.result == .noneType do throw (CheckError.typeMismatch sig.result .noneType)
      if os.isSome then throw (CheckError.escapingReference sig.name)
    | some e, none => match sig.resultOut with
      | some out => do
        checkInitValue prog out.ty e (checkReturnValue prog e)
        throw (CheckError.invalidReturn sig.name)
      | none => do
        if sig.result == .noneType && sig.params.head?.any (·.conv == .out) then
          checkAssign prog (.var "self") e
        else
          checkInitValue prog sig.result e (checkReturnValue prog e)
    | some e, some os => do
      if ← noneValue e then
        expect sig.result .noneType
        throw (CheckError.escapingReference sig.name)
      if ← valueReturn prog e then
        checkInitValue prog sig.result e (checkExpr prog e)
        throw (CheckError.escapingReference sig.name)
      let (t, located) ← refReturn prog sig.name e sig.result
      expect sig.result t
      let some _ := located | throw (CheckError.escapingReference sig.name)
      unless (returnsHeld e || (← refShapes prog e).all (withinOrigin os (isView t))) && !(← tempOrigin prog true e) do
        throw (CheckError.escapingReference sig.name)
    leaveReturn prog
  | .loopExit k => checkLoopExit prog k
  | .dropIfPresent p => checkDrop prog p true
  | .drop p => checkDrop prog p false
  | .ifElse .. | .whileLoop .. => pure ()

end MojoGrimoire.Check
