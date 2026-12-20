import MojoGrimoire.Check.ArgOrder
import MojoGrimoire.Check.Binary
import MojoGrimoire.Check.ListInit
import MojoGrimoire.Check.Invocation
import MojoGrimoire.Check.ValueCall
import MojoGrimoire.Check.RefCall

/-!
The checking of expressions and of the arguments of calls.

The mutual recursion follows the operands from left to right. The rules
for taking locations and passing references are in `Pass`, those for
transfers in `Transfer` and those for late reads in `Change`. A function
name used as a value and a call through such a value use `ValueCall`.
`print` used as a value has type `None`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

mutual
/-- The type of the expression `e`. Only `print` accepts a string literal. A call that returns a reference
gives the value it points to, copied implicitly, unless `asRef` holds: then
the reference itself is bound, by `ref`, and a place is read. -/
def checkExprAs (prog : Program) (asRef : Bool) (e : Expr) (late := false)
    (target : Option Place := none) (scalarArg := false) (project : Signature → Signature := id) : CheckM Ty :=
  match e with
  | .int _ => pure .int
  | .bool _ => pure .bool
  | .str s => pure (.str s)
  | .place p => do checkIndices prog p; usePlace prog asRef p
  | .transfer p => do requireOwnOrigin prog p; checkIndices prog p; transferPlace prog p
  | .copy p => do
    rejectNoneCopy prog p (typePlace prog p)
    checkIndices prog p
    requireCopyable prog (← readPlace prog p)
  | .call f args => do
    if let .place p :: rest := args then
      resolveCallee prog f (typePlace prog p)
      typeFirst prog f (typePlace prog p) (rest.attach.map fun ⟨a, _⟩ => (a, typeArg prog a))
    else resolveCallee prog f
    requireInPlace f args
    rejectCalledVar prog f (typeArgs prog args)
    match callSig prog f with
    | .ok sig =>
      let sig ← literalResult prog f sig args
      checkInvocation prog f sig args.length (ownArgs prog args) (locationArgs prog sig.params args)
        (fun fit => checkArgs prog fit f .call sig.params args sig.params.length args.length)
        (finishCall prog asRef late f (project sig) args)
    | .error err =>
      match f, args, err with
      | "$caught", [], .unknownVariable _ => pure (errorTy prog)
      | "Error", es, .unknownVariable _ | "$raise", es, .unknownVariable _ =>
        checkErrorCall f es (operation (printArgs prog es) (finishPrint prog es))
      | "iter", es, .unknownVariable _ | "next", es, .unknownVariable _ =>
        checkIteration prog f es (ownArgs prog es) (checkArgs prog .call f .call · es 1 1)
      | "range", es, .unknownVariable _ => do
        finishRangeLoads prog es (← checkRange prog .value es (fun p _ => checkIndices prog p)
          (fun a _ => typeArg prog a) (fun a _ => checkExprAs prog false a true))
      | rangeMore, [.place (.var x)], .unknownVariable _
      | rangeNext, [.place (.var x)], .unknownVariable _ =>
        checkCursor prog x (f == rangeNext)
      | "len", [e], .unknownVariable _ =>
        let read : CheckM Ty := match e with
          | .place p => do checkIndices prog p; readPlace prog p
          | e@(.list t es) =>
            if emptyFirst e then rejectAfter (typeArgs prog es) (.noMatchingInit .unknown)
            else if t matches .array .. then lenLiteral prog false es
            else checkExprAs prog false e
          | e => do checkExprAs prog (← locOf prog e).isSome e
        lenCall prog args (typeArgs prog args)
          (operation read fun t => do settleOperands prog .getters args; pure t)
      | "len", _, .unknownVariable _ => lenCall prog args (typeArgs prog args) (pure .unknown)
      | "print", ps, .unknownVariable _ | "String", ps, .unknownVariable _ =>
        let construct := f == "String"
        checkWriting prog f ps (ownArgs prog ps false construct) (printArgs prog ps construct)
      | _, _, .missingMethod .. | _, _, .noMatchingInit .. | _, _, .ambiguousCall .. =>
        rejectAfter (typeArgs prog args) err
      | _, _, _ => rejectStringMethod prog f args (typeArgs prog args) err
  | .method p m args => do
    checkIndices prog p
    let t ← placeTy prog p
    match listInitElem t m, args with
    | some u, [e] => do
      readInitReceiver prog p
      checkListSource prog u true e (fun p _ => checkIndices prog p) (fun a _ => typeArg prog a)
        (fun a _ asRef late => checkExprAs prog asRef a late)
    | some u, args => do
      readInitReceiver prog p
      unless args.isEmpty do rejectAfter (ownArgs prog args) (.noMatchingMethod m)
      pure (.list u)
    | none, args => do
      let sig ← resolveMethodArgs prog t m args (typeArgs prog args)
      let r ← methodCall prog asRef p t m args (project sig) (ownArgs prog args) fun fit =>
        checkArgs prog fit m (if t matches .struct _ then .call else .value) sig.params args sig.params.length args.length
      afterMethod prog t p m
      pure r
  | .unary op a => do
    rejectMisfit (unaryOperandMisfit prog op a (← operandTy prog a)) do
      discard (typeArg prog a); literalArgs prog a true
    let ta ← checkExprAs prog (op != .neg) a
    if op == .not && builtinTested ta then rejectFolded
    lift (methodUnaryTy prog op a ta)
  | original@(.binary op a b) | original@(.withDrops (.binary op a b) _ _ _) =>
    checkBinaryTemps prog original fun delayed right =>
      checkBinary prog op a b (typeArg prog a) (typeArg prog b) (checkExprAs prog · a delayed)
        (checkExprAs prog · b delayed) (literalArgs prog a) (literalArgs prog b · true)
        (fun fit prm => do let _ ← checkArg prog fit (binaryMethod op) prm .operand b) right
  | .list .unknown [] => throw (CheckError.invalidType .unknown)
  | l@(.list .unknown (e :: es)) => do
    let lit : CheckM Ty := bareLiteral prog late l do
      let u := textual (← checkExprAs prog false e true)
      let t := Ty.array u (es.length + 1)
      unless declarableTy prog u do throw (typeError prog t)
      recheckElements prog e es
        (checkArgs prog .call literalCallee .operand (es.map fun _ => ⟨.owned, "value", u⟩) es
          es.length es.length)
      loadLiteral prog late (e :: es) t
    typedFirst (do ownArgs prog (e :: es); literalElems prog (e :: es)) (copyLast lit)
  | .list .int [e] => do expect .int (← checkExprAs prog false e (late || scalarArg)); pure .int
  | .list .int es => do
    rejectIntElems prog .call es (fun p _ => typePlace prog p) (fun a _ => checkExprAs prog false a)
    pure .int
  | .list t es => typedFirst (do rejectHiddenIndex prog t; ownArgs prog es) do
    let u ← literalElem prog (.init t) t es.length
    recheckBuilt prog es (← checkArgs prog (.init t) (typeName t) .operand
      (es.map fun _ => ⟨.owned, "value", u⟩) es es.length es.length)
    loadStanding prog es (loadLiteral prog late es t)
  | .listInit u [e] => do
    rejectTypeName prog u
    checkListSource prog u false e (fun p _ => checkIndices prog p) (fun a _ => typeArg prog a)
      (fun a _ asRef late => checkExprAs prog asRef a late)
  | .listInit u args => do
    rejectTypeName prog u
    rejectAfter (ownArgs prog args) (.noMatchingInit (.list u))
  | .withDrops e pre early post =>
    checkCleanup prog e late target pre (early ++ post) (checkExprAs prog asRef e · target false
      (if e matches .call .. | .method .. then project else id))
  | .temp x e => do
    if scalarArg && (e matches .list .int [_]) then checkExprAs prog asRef e false none true
    else checkTemp x (← checkExprAs prog asRef e)
  | .funRef f => funRefAt prog f target
  | .callValue t c args =>
    have := Ty.sizeOf_pos t
    checkValueCall prog asRef late t c args (checkExprAs prog false c) (typeArgs prog args)
      (ownArgs prog (c :: args)) (checkArgs prog .call valueCallee .call · (c :: args) · ·)
  termination_by (sizeOf e, 0)

/-- The writable values of a call are read by reference. -/
def printArg (prog : Program) (e : Expr) (construct := false) : CheckM Unit :=
  match e with
  | .str _ => pure ()
  | .withDrops (inner@(.list ..)) _ _ _ => printArg prog inner construct
  | e => writableArg prog construct e (checkExprAs prog true e true)
  termination_by (sizeOf e, 4)

/-- Check and mark each argument of a writing operation. -/
def printArgs (prog : Program) (es : List Expr) (construct := false) : CheckM (List Nat) :=
  match es with
  | [] => pure []
  | e :: es => do
    printArg prog e construct
    pure ((← mark) :: (← printArgs prog es construct))
  termination_by (sizeOf es, 3)

/-- The type of the argument `e` of `range`, or of an element of one, as
the compiler types it before the form of `range` that fits: a place by
`typePlace`, a call by reference (#363), without releases (#38).
For a subscript read late (`lateGetter`), unless it is read `atOnce`, what
its match makes in the tier of copies (`copyTier`) waits for the match of
the operation that takes it (#1398). -/
def typeArg (prog : Program) (e : Expr) (atOnce := false) : CheckM Ty :=
  match e with
  | .withDrops a .. => typeArg prog a atOnce
  | .place p => do
    typePlace prog p
    placeTy prog p
  | .list .unknown es | .list .int es@([]) | .list .int es@(_ :: _ :: _) => do typeArgs prog es; pure .unknown
  | .call f es => do
    if !atOnce && lateGetter prog f && (← get).copyChecks then
      ownArgs prog es
      withoutCopies (checkExprAs prog true (.call f es))
    else checkExprAs prog true (.call f es)
  | e => checkExprAs prog (callForm e) e
  termination_by (sizeOf e, 1)

/-- Types each of the expressions `es` (`typeArg`). -/
def typeArgs (prog : Program) : List Expr → CheckM Unit
  | [] => pure ()
  | e :: es => do let _ ← typeArg prog e; typeArgs prog es
  termination_by es => (sizeOf es, 2)

/-- Types the own expressions of the arguments `es` of a call, as the
compiler does before it matches them with the parameters (#89): a literal
by its elements, any other by `typeArg`, without the releases (#38).
Those of a literal that initializes a value come `atOnce`. -/
def ownArgs (prog : Program) (es : List Expr) (atOnce := false) (construct := false) :
    CheckM Unit :=
  match es with
  | [] => pure ()
  | .list t es :: rest => do
    rejectHiddenIndex prog t
    ownArgs prog es atOnce
    ownArgs prog rest atOnce construct
  | .withDrops e .. :: rest => ownArgs prog (e :: rest) atOnce construct
  | e :: rest => do
    unless construct && (← noneValue e) do discard (typeArg prog e atOnce)
    ownArgs prog rest atOnce construct
  termination_by (sizeOf es, 2)

/-- Types the elements of `e`, a literal (`ownArgs`), or `e` itself if `any`. -/
def literalArgs (prog : Program) (e : Expr) (atOnce : Bool) (any := false) : CheckM Unit :=
  match e with
  | .list _ es => ownArgs prog es atOnce
  | e => if any then discard (typeArg prog e atOnce) else pure ()
  termination_by (sizeOf e, 3)

/-- Checks, in order, the elements `es` of a literal with no type expected,
after their own expressions are typed (#96). -/
def literalElems (prog : Program) : List Expr → CheckM Unit
  | [] => pure ()
  | e@(.list .unknown _) :: rest => do let _ ← checkExprAs prog false e; literalElems prog rest
  | _ :: rest => literalElems prog rest
  termination_by es => (sizeOf es, 3)

/-- Checks the elements `es` of a literal passed to `len`, the first by
`lenFirst`, the rest at its type, `String` for a literal (#341, #238). -/
def lenLiteral (prog : Program) (late : Bool) : List Expr → CheckM Ty
  | [] => throw (CheckError.noMatchingInit .unknown)
  | e :: es => typedFirst (ownArgs prog (e :: es)) <| tierLast do
    let u := textual (← lenFirst prog e)
    let t := Ty.array u (es.length + 1)
    unless declarableTy prog u do throw (typeError prog t)
    recheckElements prog e es
      (checkArgs prog (.init t) literalCallee .operand (es.map fun _ => ⟨.owned, "value", u⟩) es
        es.length es.length)
    loadLiteral prog late (e :: es) t
  termination_by es => (sizeOf es, 3)

/-- The type of the first element `e` of a literal passed to `len`
(`lenLiteral`). -/
def lenFirst (prog : Program) : Expr → CheckM Ty
  | .list (.array ..) es => lenLiteral prog true es
  | e => checkExprAs prog false e true
  termination_by e => (sizeOf e, 4)

/-- Checks the index expressions of the place `p` (`indicesOf`). The
compiler types a place from its variable outward, the variable, then each
field and each subscript in turn, and each index once the place it
indexes is typed (#142, #227, #96 part 10, #335). A place through a
struct's getter, which has no type here (`throughGetter`), is not. -/
def checkIndices (prog : Program) (p : Place) : CheckM Unit := do
  indicesOf prog (!(← throughGetter prog p)) p
  termination_by (sizeOf p, 3)

/-- Check the root call and each index in order. A subscript locates
its base before evaluating the index, then checks constant bounds
(`checkConstantIndex`). When `typed` holds the base must have an
indexable type. A transfer requires a whole transferable base. -/
def indicesOf (prog : Program) (typed : Bool) : Place → CheckM Unit
  | .var _ => pure ()
  | .deref x e => checkDeref prog x e (checkExprAs prog true e (project := locating))
  | .field p _ => indicesOf prog typed p
  | .index p i => do
    indicesOf prog typed p
    (if typed then do
      let t ← placeTy prog p
      rejectMissingGetter prog (some t)
      checkSubscriptType prog t i (typeArg prog i) else pure () : CheckM Unit)
    let base ← operandTy prog (.place p)
    rejectMissingGetter prog base
    let k ← mark
    checkIndex prog base i
    subscript prog p k
    checkConstantIndex prog p i base
  | .transferred p => do
    requireOwnOrigin prog p
    indicesOf prog typed p
    let _ ← requireTransferable prog p
  termination_by p => (sizeOf p, 2)

/-- Checks the index `i` of a place of type `base`, an `Int`. An index of a
list, array or range is an argument of `__getitem__`. Only the first
two overload it (`overloaded`). Elaboration names a temporary origin argument in
an index and destroys it there, as the compiler does (#377). A list or range
index's misfit comes first (`listIndexOrder`). An index is read at once, so a
literal loads the getters of its elements here. -/
def checkIndex (prog : Program) (base : Option Ty) (i : Expr) : CheckM Unit := do
  if let .list t _ := i then rejectHiddenIndex prog t
  let m := "__getitem__"
  let many := base.any (overloaded · m)
  if many || (base.bind rangeType?).isSome then
    let fit := if many then Fit.overload m else .call
    if i matches .place _ | .list .. | .str _ then
      listIndexOrder base (literalArgs prog i false) do
        let _ ← checkArg prog fit m ⟨.read, "idx", .int⟩ .value i
        if let .list _ es := i then discard (finishGetterLoads prog es (.source []) .int)
    else resultCopyLast i fit .int (checkExprAs prog · i) (returnsRef prog i)
  else do expect .int (← checkExprAs prog false i)
  termination_by (sizeOf i, 4)

/-- Rejects `p^` when the value in `p` has no origin of its own
(`noOwnOrigin`), as the compiler does once it has typed `p` (#85, #119):
before it looks at what is initialized or invalidated, at a constant
index, or at the parameter `p^` is passed to, or a struct's getter
(`subscriptTransfer`). -/
def requireOwnOrigin (prog : Program) (p : Place) : CheckM Unit := do
  tryCatch (typePlace prog p) (throw <| subscriptTransfer prog p ·)
  if ← noOwnOrigin p then throw (CheckError.transferFromElement p)
  termination_by (sizeOf p, 1)

/-- Type the place from its root out, checking each subscript and
transfer at its own position before errors of later phases. -/
def typePlace (prog : Program) : Place → CheckM Unit
  | .var x => do let _ ← lookup x
  | .deref x e => checkDeref prog x e (checkExprAs prog true e (project := locating))
  | .field p f => typeField prog p f (typePlace prog p)
  | .index p i => do
    typePlace prog p
    let t ← placeTy prog p
    rejectMissingGetter prog (some t)
    checkSubscriptType prog t i (typeArg prog i)
    checkIndex prog (some t) i
    let _ ← placeTy prog (.index p i)
  | .transferred p => do
    typePlace prog p
    requireMovable prog p
  termination_by p => (sizeOf p, 0)

/-- Checks `args` of a call of `callee` against `params`, in order, and
gives each argument's places, read once every argument is evaluated, with
the changes recorded when it was checked. A located call that returns a
reference, passed by reference, is passed uncopied, and must be mutable
for `mut`; one with a temporary origin is checked as a value. A value
passed `mut` is a temporary that may not change (`temporaryPassedMut`,
#81). `n` and `m` are the parameter and argument counts, for the arity
error. `fit` says how a misfit is reported; a literal passed to a function
or a method is converted to its parameter's type. A failed match
waits for the arguments after it (`argRest`, #335). -/
def checkArgs (prog : Program) (fit : Fit) (callee : Name) (load : ArgLoad) :
    List Param → List Expr → Nat → Nat → CheckM (List (List Place × Nat))
  | [], [], _, _ => pure []
  | prm :: prms, e :: args, n, m => do
    let obtained := argLoadOf load callee args e
    let l ← checkArg prog fit callee prm obtained (argChecked obtained e)
      (argRest load (misfitRest (ownArgs prog args) (checkArgs prog fit callee load prms args n m)))
    let l ← argLocs prog obtained e l
    pure (l :: (← checkArgs prog fit callee load prms args n m))
  | _, _, n, m => throw (fit.misfit (CheckError.arityMismatch callee n m))
  termination_by _ args _ _ => (sizeOf args, 2)
  decreasing_by
    all_goals
      have h := sizeOf_argChecked_le (argLoadOf load callee args e) e
      simp only [List.cons.sizeOf_spec] at *
      apply Prod.Lex.left
      omega

/-- Checks one argument against `prm` and gives the places read late
with their mark. `rest` checks what follows (`argRest`). A string fits
no overload. An untyped literal holding an empty one needs a
list or array (#341). Its written type is checked before its convention
(#367). For `extend`, even the literal's elements must fit the overload
(#907). -/
def checkArg (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) :
    Expr → (rest : Option (CheckError → CheckM Unit) := none) → CheckM (List Place × Nat)
  | .place p, rest => do
    checkIndices prog p
    deferMatch? rest (discard (typeArg prog (.place p))) (passPlaceArg prog fit callee prm p)
  | .list t es, rest => deferList? (!elementCallee callee) rest (ownArgs prog es) <|
    turnLiteral prog callee prm (.list t es) do
    rejectTypeName prog t
    passValue fit callee prm.conv
    let stands ← literalStands callee load
    let t' ← if t == .int && es.length != 1 then do
        rejectIntElems prog fit es (fun p _ => typePlace prog p) (fun a _ => checkExprAs prog false a)
        pure prm.ty
      else if t == .unknown && holdsEmpty (.list t es)
          && !(prm.ty matches .list _ | .array ..) then
        rejectEmpty fit callee prm.ty es (typeArgs prog es)
      else if !(t matches .list _ | .array ..) || fit matches .init _ then
        withStanding stands <|
          checkExprAs prog false (.list t es) true none (load.borrowedBy prm)
      else do
        let elemFit := if fit matches .overload "extend" then fit else Fit.call
        let u ← literalElem prog elemFit t es.length
        withStanding stands do
          buildArg prog es t (← checkArgs prog elemFit (typeName t) .operand
            (es.map fun _ => ⟨.owned, "value", u⟩) es es.length es.length)
        pure t
    expectLiteralArg fit callee prm.ty es t'
    pure (← nestedLocs prog (.list t es), ← mark)
  | .transfer p, rest =>
    passTransferArg prog fit callee prm p (requireOwnOrigin prog p) (checkIndices prog p) rest
  | e, rest =>
    let e := passedArg prm e
    passExprArg prog fit callee prm e (checkExprAs prog · e true none
      (load.borrowedBy prm)) (pure ()) (discard (typeArg prog e)) rest
  termination_by e => (sizeOf e, 3)
  decreasing_by
    all_goals first
      | decreasing_tactic
      | exact lex_of_le (sizeOf_passedArg_le prm _) (by decide)

end

end MojoGrimoire.Check
