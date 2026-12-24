import MojoGrimoire.Check.CallArms
import MojoGrimoire.Check.NoCopy

/-!
The checking of expressions and of the arguments of calls.

The recursion follows the operands from left to right. The rules
for taking locations and passing references are in `Pass`, those for
transfers in `Transfer` and those for late reads in `Change`. A function
name as a value and a call through such a value use `ValueCall`, and
a call of an undeclared name and a method call `CallArms`.
`print` as a value has type `None`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

mutual
/-- The type of the expression `e`. Only `print` accepts a string literal. A
reference that a call returns gives the value it points to, copied implicitly,
unless `asRef` holds: then `ref` binds it, and a place is read. -/
def checkExprAs (prog : Program) (asRef : Bool) (e : Expr) (late := false)
    (target : Option Place := none) (scalarArg := false) (project : Signature → Signature := id) : CheckM Ty :=
  match e with
  | .int _ => pure .int
  | .num x => pure (.num x.ty)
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
    | .ok declared =>
      let sig ← literalResult prog f declared args
      checkInvocation prog f sig args.length (ownArgs prog args)
        (do pure ((← sharedLocs prog f declared none args) ++ (← locationArgs prog sig.params args)))
        (fun fit => do
          misfitsInTurn f sig.params <| args.attach.map fun ⟨a, _⟩ p => do
            unless a matches .withDrops .. do discard (checkArg prog fit f p .call a)
          checkArgs prog fit f .call sig.params args sig.params.length args.length)
        (finishCall prog asRef late f (project sig) args)
    | .error err =>
      let builtin := builtinCall prog f args err (typeArgs prog args) (ownArgs prog args)
        (printArgs prog args) (checkArgs prog .call f .call · args 1 1) (fun p _ => checkIndices prog p)
        (fun a _ => typeArg prog a) (fun a _ => checkExprAs prog false a true)
      match f, args, err with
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
      | f, w :: ps, _ =>
        if writesText f then checkWriter prog f w ps (ownArgs prog ps) (printArgs prog ps) else builtin
      | _, _, _ => builtin
  | .method p m args => do
    rejectLackedMember prog p m
    checkMethodCall prog asRef p m args project (checkIndices prog p) (typeArgs prog args) (ownArgs prog args)
      (fun fit load prms => checkArgs prog fit m load prms args prms.length args.length)
      fun u => match args with
        | [e] => checkListSource prog u true e (fun p _ => checkIndices prog p) (fun a _ => typeArg prog a)
          (fun a _ asRef late => checkExprAs prog asRef a late)
        | _ => pure .unknown
  | .unary op a => do
    rejectMisfit (unaryOperandMisfit prog op a (← operandTy prog a)) do
      discard (typeArg prog a); literalArgs prog a true
    let ta ← checkExprAs prog (!op.isArithmetic) a
    checkedUnaryTy prog op a ta
  | original@(.binary op a b) | original@(.withDrops (.binary op a b) _ _ _) =>
    checkBinaryTemps prog original fun delayed right =>
      checkBinary prog op a b (typeArg prog a) (typeArg prog b) (checkExprAs prog · a delayed)
        (checkExprAs prog · b delayed) (literalArgs prog a) (literalArgs prog b · true)
        (fun fit prm => do let _ ← checkArg prog fit (binaryMethod op) prm .operand b) right
  | .list .unknown [] => throw (CheckError.invalidType .unknown)
  | l@(.list .unknown (e :: es)) => do
    let lit : CheckM Ty := bareLiteral prog late l do
      let u := textual (← checkExprAs prog false e true)
      let u ← sharedPointer prog u (e :: es)
      checkSharedAccess u (e :: es)
      checkArrayLiteral prog late e es u fun _ =>
        checkArgs prog .call literalCallee .operand (es.map fun _ => ⟨.owned, "value", u⟩) es
          es.length es.length
    typedFirst (do ownArgs prog (e :: es); literalElems prog (e :: es)) (copyLast lit)
  | .list t@(.listIter ..) [e] => do rejectOriginNames t; givenPointer t (← checkExprAs prog false e) e
  | .list t@(.struct s) [e] => do
    if (heldParts s).2.isEmpty then
      return ← typedFirst (do rejectHiddenIndex prog t; ownArgs prog [e]) (throw (typeError prog t))
    rejectOriginNames t
    unless reachesHeld prog s do throw (.noMatchingInit t)
    givenPointer t (← checkExprAs prog false e) e
  | .list .int [e] => do expect .int (← checkExprAs prog false e (late || scalarArg)); pure .int
  | .list .int es => do
    rejectIntElems prog .call es (fun p _ => typePlace prog p) (fun a _ => checkExprAs prog false a)
    pure .int
  | .list t es => typedFirst (do rejectHiddenIndex prog t; ownArgs prog es) do
    let u ← literalElem prog (.init t) t es.length
    checkSharedAccess u es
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
  | .withDrops e pre early post => do
    -- What dies after `e` may be gone already (`Elab.endAt`).
    let held := e matches .withDrops _ [] [] []
    let t ← checkCleanup prog e late target pre (if held then post else early ++ post) (checkExprAs prog asRef e ·
      target false (if e matches .call .. | .method .. then project else id))
    if held then early.forM (checkDrop prog · true)
    pure t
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
  | .funRef f => if isAmbiguousName f && !construct then throw (.typeMismatch (.struct "Writable") .unknown)
    else writableArg prog construct e (funRefTy prog f)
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

/-- Types the own expressions of the arguments `es` of a call, before they
are matched with the parameters (#89): a literal
by its elements, any other but an `unsettled` one by `typeArg`, without the
releases (#38).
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
    unless unsettled e || construct && (← noneValue e) do discard (typeArg prog e atOnce)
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
    if (← sharedPointer prog u (e :: es)) == u then checkSharedAccess u (e :: es)
    checkArrayLiteral prog late e es u fun t =>
      checkArgs prog (.init t) literalCallee .operand (es.map fun _ => ⟨.owned, "value", u⟩) es
        es.length es.length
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
  | .field p f => do
    indicesOf prog typed p
    if isElementField f then checkTupleIndex prog p f (← placeTy prog p)
  | .index p i => do
    rejectLackedMember prog p typeSubscript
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
    unless ← fieldOfValue prog p do discard (requireTransferable prog p)
  termination_by p => (sizeOf p, 2)

/-- Checks the index `i` of a place of type `base`, an `Int`. An index of a
list, array or range is an argument of `__getitem__`. Elaboration names and
destroys a temporary origin argument there (#377). A list or range
index's misfit comes first (`listIndexOrder`). An index is read at once, so a
literal loads the getters of its elements here. -/
def checkIndex (prog : Program) (base : Option Ty) (i : Expr) : CheckM Unit := do
  if let .list t _ := i then rejectHiddenIndex prog t
  let m := "__getitem__"
  let fit := base.elim .call (callFit · m)
  unless fit matches .call do
    if i matches .place _ | .list .. | .str _ then
      listIndexOrder base (literalArgs prog i false) do
        let _ ← checkArg prog fit m ⟨.read, "idx", .int⟩ .value i
        if let .list _ es := i then discard (finishGetterLoads prog es (.source []) .int)
    else resultCopyLast i fit .int (checkExprAs prog · i) (returnsRef prog i)
    return
  expect .int (← checkExprAs prog false i)
  termination_by (sizeOf i, 4)

/-- Rejects `p^` when the value in `p` has no origin of its own
(`noOwnOrigin`), as the compiler does once it has typed `p` (#85, #119):
before it looks at what is initialized or invalidated, at a constant
index, or at the parameter `p^` is passed to, or a struct's getter
(`subscriptTransfer`). The look leaves the state as it was: `checkIndices`
types `p` again, and with it the temporaries that `p` makes. -/
def requireOwnOrigin (prog : Program) (p : Place) : CheckM Unit := do
  let s ← get
  tryCatch (typePlace prog p) (throw <| subscriptTransfer prog p ·)
  unless ← fieldOfValue prog p do
    if ← noOwnOrigin p then throw (originless p)
  set s
  termination_by (sizeOf p, 1)

/-- Type the place from its root out, checking each subscript and
transfer at its own position before errors of later phases. -/
def typePlace (prog : Program) : Place → CheckM Unit
  | .var x => do let _ ← lookup x
  | .deref x e => checkDeref prog x e (checkExprAs prog true e (project := locating))
  | .field p f => typeField prog p f (typePlace prog p)
  | .index p i => do
    rejectLackedMember prog p typeSubscript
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
        checkSharedAccess u es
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
