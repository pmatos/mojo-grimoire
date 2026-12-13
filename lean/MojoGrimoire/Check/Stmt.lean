import MojoGrimoire.Check.Subscript
import MojoGrimoire.Check.Target
import MojoGrimoire.Check.PrintDrops
import MojoGrimoire.Check.Printable
import MojoGrimoire.Check.Exit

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
not be assigned whole once some of its fields were assigned. Assigning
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
`valueFirstPreludeNames`, a name of the value that names nothing in scope
comes first, but in an augmented assignment (`rejectDeclaration`, #890;
the value's other errors are #942's). So is an assignment to a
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
the value may not invalidate a place the index is read from (#127). As
`p op= e` is read as `p = p op e`, which evaluates the indices of `p`
twice where the compiler evaluates them once (#198), `p = p op e` into the
element of an `Int` is rejected as `notAList`, as before #127, unless each
index of `p` is a constant or a variable. A loop whose body can reach
its end and leaves a part moved out, a part that may hold a value, a
touched part, a piece or an invalidated reference that the state before
the loop lacks is checked once more from the state before it with those
added, since the next iteration starts so; the state after the loop has
them too. The changes recorded for operands start afresh with each
statement.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The type of the expression `e`, used as a value. -/
def checkExpr (prog : Program) (e : Expr) : CheckM Ty := checkExprAs prog false e

/-- Checks a value printed by `print`: a string literal, or a value that
`print` can write. `print` reads a place by reference, so it copies
nothing, and a call that returns a reference gives the value it points
to, uncopied. -/
def checkPrintArg (prog : Program) : Expr → CheckM Unit
  | .str _ => pure ()
  | .withDrops (inner@(.list ..)) _ _ _ => checkPrintArg prog inner
  | e => do
    let t ← match e with
      | .place p => do checkIndices prog p; readPlace prog p
      | e => checkExprAs prog true e true
    unless printable t do throw (CheckError.notPrintable t)

/-- The arguments among `args` that the parameters `params` take by
reference, not by value and not as `out`, the receiver of a method first. -/
def borrowingArgs (prog : Program) (params : List Param) (args : List Expr) : List Expr :=
  (params.zip args).filterMap fun (prm, a) =>
    if passedByValue prog prm || prm.conv == .out then none else some a

/-- Rejects the assignment of the value `e` to the place `p` inside an
element of a list when `e` is a call that builds its result in `p` and is
passed `mut` that list, or a place that holds it: Mojo reports the result
as aliased with the argument. A direct or indirect call, including an
initializer, builds its result in place unless the result is passed by
value (`byValueIn`) or is a reference. A generic result, such as the
element that a list method gives, is always built in place.
`List[u](e)` builds its result in place too, and passes `e` by `ref`
(#103). -/
def checkConstructed (prog : Program) (p : Place) (e : Expr) : CheckM Unit := do
  let builds (sig : Signature) := sig.origin.isNone && (sig.generic || !byValueIn prog sig.result)
  let changed ← match e with
    | .callValue (.fn ps r _) _ args =>
      if builds (fnSig ps r) then changedArgs prog (fnParamList ps) args else pure []
    | .call f args => match callSig prog f with
      | .ok sig => if builds sig then changedArgs prog sig.params args else pure []
      | .error _ => pure []
    | .method q m args => match methodSig prog (← placeTy prog q) m args.length with
      | .ok sig => if builds sig then changedArgs prog sig.allParams (.place q :: args) else pure []
      | .error _ => pure []
    | .listInit u [a] => changedArgs prog [⟨.ref, "iterable", .list u⟩] [a]
    | _ => pure []
  let borrowed ← match e with
    | .callValue (.fn ps r _) _ args =>
      if builds (fnSig ps r) then pure (borrowingArgs prog (fnParamList ps) args) else pure []
    | .call f args => match callSig prog f with
      | .ok sig => if builds sig then pure (borrowingArgs prog sig.params args) else pure []
      | .error _ => pure []
    | .method q m args => match methodSig prog (← placeTy prog q) m args.length with
      | .ok sig => if builds sig then pure (borrowingArgs prog sig.allParams (.place q :: args)) else pure []
      | .error _ => pure []
    | _ => pure []
  let vars := (← get).vars
  for q in changed do
    for m in resolvePlace vars q do
      let ms ← shapeOf prog m
      for t in resolvePlace vars p do
        if invalidates ms (← shapeOf prog t) then throw (CheckError.argumentExclusivity q)
  for a in borrowed do
    let places ← match a with
      | .place q => pure (resolvePlace vars q)
      | _ => locsOf prog a
    for m in places do
      let ms ← shapeOf prog m
      for t in resolvePlace vars p do
        if invalidates (← shapeOf prog t) ms then throw (CheckError.argumentExclusivity m)

/-- Types the own expression of the argument `e`, which the compiler types
before it checks the call's misfit (#89): a call by reference, as
`misfitFirst` checks it before the copy of what it returns, and any other
argument as its own expression (`ownArgs`), but a place through a struct's
getter, which the model types only as a call (`throughGetter`, #198).
A place whose subscript has a setter and no getter is `missingMethod` of
its getter, before its index and the arguments after it (`rejectSetterOnly`,
#298). -/
def argOwn (prog : Program) : Expr → CheckM Unit
  | e@(.call ..) | e@(.method ..) => do let _ ← checkExprAs prog true e
  | .place p => do
    rejectSetterOnly prog p
    unless ← throughGetter prog p do ownArgs prog [.place p]
  | e => ownArgs prog [e]

/-- Types the own expression of the value `e`, which the compiler types
before it converts `e` to the type expected (#96 part 11): a literal with
no type expected in full, since its own elements give its type, and any
other value as an argument (`argOwn`). -/
def valueOwn (prog : Program) : Expr → CheckM Unit
  | e@(.list .unknown _) => do let _ ← checkExpr prog e
  | e => argOwn prog e

/-- Checks the value `e` that initializes a value of the type `t`, given
`value`, which checks it and gives its type. A literal with no type expected,
where `t` is not a list or an array, fits no initializer of `t`: Mojo calls
`t`'s initializer with the elements, which none takes (#46). A literal of
any length but 1 where an `Int` is expected initializes it, and fits no
initializer (`rejectIntLiteral`, #153, #154). In both, the elements' own
expressions are typed first (`ownArgs`, #96 part 11). -/
def checkInitValue (prog : Program) (t : Ty) (e : Expr) (value : CheckM Ty) : CheckM Unit := do
  if let some es := wrongIntLiteral e then
    typedFirst (ownArgs prog es) <| copyLast do
      rejectIntElems prog (.init t) es (fun p _ => typePlace prog p) (fun a _ => checkExpr prog a)
    return
  if let .list .unknown es := e then
    unless t matches .list _ | .array .. do
      rejectAfter (ownArgs prog es) (CheckError.noMatchingInit t)
  typedFirst (valueOwn prog e) do
    misfitFirst e .call t fun r => if r then checkExprAs prog true e else valueAt prog t e value

/-- The type of the value of `return e`: a variable that the function owns
is moved out, and any other expression is checked as usual. -/
def checkReturnValue (prog : Program) : Expr → CheckM Ty
  | .place (.var x) => do
    let v ← lookup x
    if v.access == .owned then transferPlace prog (.var x) else copyPlace prog (.var x)
  | e => checkExpr prog e

/-- Checks a local declaration's name, type and optional initializer before
introducing its slot. A type that names no type of the program is rejected
first; then errors in the initializer take their ordinary place among the
duplicate-name and invalid-type diagnostics. -/
def checkDeclInput (prog : Program) (x : Name) (t : Ty) (init : Option Expr) : CheckM Unit := do
  rejectTypeName prog t
  if (← get).vars.any (·.name == x) then
    let own := match init with
      | some e@(.list ..) => if declarableTy prog t then checkInitValue prog t e (checkExpr prog e)
          else valueOwn prog e
      | some e => valueOwn prog e
      | none => pure ()
    typedFirst own (throw (CheckError.duplicate x))
  unless declarableTy prog t do
    if let (.unknown, some e) := (t, init) then let _ ← checkExpr prog e
    throw (typeError prog t)
  if let some e := init then checkInitValue prog t e (checkExpr prog e)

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
optional initializer, and introduces its slot. -/
def checkDecl (prog : Program) (x : Name) (t : Ty) (init : Option Expr) : CheckM Unit := do
  checkDeclInput prog x t init
  let us := if init.isSome then [] else [[]]
  let hs := if init.isSome then [[]] else []
  modify fun s => { s with vars := ⟨x, t, .owned, us, [], hs, [], []⟩ :: s.vars }

/-- Whether `e` is a list literal whose element type is not known yet: a
value that no initializer of a struct takes. -/
def listUnknown : Expr → Bool
  | .list .unknown _ => true
  | _ => false

/-- The check of an assignment to `p` whose value `e` reads `p` itself as
the left operand of a binary operator: the value is located before the
place, so the indices of `p` are checked twice and an element of an `Int`
may not be `p` (#198, #127). -/
def rejectBinarySelf (prog : Program) (p : Place) (e : Expr) : CheckM Unit :=
  match e with
  | .binary _ (.place q) _ =>
    if q == p && !plainIndices p then rejectIntElem prog p (checkIndices prog p) else pure ()
  | _ => pure ()

/-- Checks the assignment of the value `e` to the place `p`. An
initializer's `return e` is checked as the assignment of `e` to its
`self` (#437): the compiler converts the value to the struct's type and
destroys the old `self`, so the same place and value checks apply. -/
def checkAssign (prog : Program) (p : Place) (e : Expr) : CheckM Unit := do
  if let .var x := p then
    if declarationTarget prog x then
      if (← findVar x).isNone then rejectDeclaration prog x e
  rejectSubscriptTarget prog p
  let value := checkExprAs prog false e false (some p)
  rejectSetterOnly prog p
  if let some g ← valueSubscript prog p then
    return ← assignGetter prog p g fun t => checkInitValue prog t e value
  let k ← mark
  let before := (← get).interior
  rejectBinarySelf prog p e
  checkIndices prog p
  unless ← throughGetter prog p do let _ ← placeTy prog p
  requireMutable p
  if listUnknown e || (wrongIntLiteral e).isSome then
    checkInitValue prog (← placeTy prog p) e value
  else typedFirst (valueOwn prog e) <| copyLast do
    let t ← tryCatch value fun err => do
      if err matches .implicitCopy _ && e matches .call .. | .method .. then
        expect (← placeTy prog p) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
      throw err
    expect (← placeTy prog p) t
  checkConstructed prog p e
  if let .index q i := p then
    if (← placeTy prog q) == .int then
      requireUnchanged prog q k
      recheckPlaces prog [i] [k]
  changePlace prog p
  let (x, path) := splitPlace p
  let v ← lookup x
  if splitPlace.indexed p || v.access matches .alias .. then
    let s ← get
    set { s with interior := before }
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

/-- Checks the statement `s` of the function `sig`, whose name, result type
and origin a `return` is checked against, when it holds no block: an `if`
and a loop are checked by `MojoGrimoire.Check.checkStmt`. An expression
statement that returns a reference through one bound to a temporary
(`tempOrigin`) is `notAPlace`, as the binding was before #80: elaboration
would destroy its value twice (#379). -/
def checkSimple (prog : Program) (sig : FunDecl) : Stmt → CheckM Unit
  | .pass => pure ()
  | .decl x t init => if x == "_" then checkDiscardDecl prog t init else checkDecl prog x t init
  | .refDecl x e => do
    if (← get).vars.any (·.name == x) then
      typedFirst (valueOwn prog e) (throw (CheckError.duplicate x))
    let (t, origins, m) ← refTarget prog sig.name e
    let sub ← refSubscripts prog e
    let tmp ← tempOrigin prog true e
    modify fun s => { s with vars := ⟨x, t, .alias origins m sub tmp, [], [], [], [], []⟩ :: s.vars }
  | .assign p e => checkAssign prog p e
  | .expr e => match e with
    | .place p => do
      checkIndices prog p
      let _ ← placeTy prog p
      locateReads prog p
    | .transfer p => do
      requireOwnOrigin prog p
      checkIndices prog p
      discard (requireTransferable prog p)
    | e => do
      checkSetter prog e
      let _ ← checkExprAs prog (← deadCall prog e).isSome e
      if ← tempOrigin prog false e then throw (CheckError.notAPlace (calleeOf e))
  | .discard e => do
    let _ ← checkExprAs prog true e
    deadValue prog e
  | .print args => do
    rejectCalledVar prog "print" (typeArgs prog args)
    let ks ← typedFirst (args.forM (argOwn prog))
      (args.attach.mapM fun ⟨e, _⟩ => do checkPrintArg prog e; mark)
    recheckPlaces prog args ks
    recheckLiterals prog args ks
    let _ ← finishGetterLoads prog args .getters .noneType
    args.forM (checkPrintLiteralDrops prog)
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
      let some (origins, _) := located | throw (CheckError.escapingReference sig.name)
      unless (← origins.allM (withinOrigin prog os)) && !(← tempOrigin prog true e) do
        throw (CheckError.escapingReference sig.name)
    checkExit prog
    modify fun s => { s with live := false }
  | .loopExit k => checkLoopExit prog k
  | .dropIfPresent p => checkDrop prog p true
  | .drop p => checkDrop prog p false
  | .ifElse .. | .whileLoop .. => pure ()

end MojoGrimoire.Check
