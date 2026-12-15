import MojoGrimoire.Check.ArgOrder
import MojoGrimoire.Check.Binary
import MojoGrimoire.Check.ListInit
import MojoGrimoire.Check.PrintDrops
import MojoGrimoire.Check.Printable
import MojoGrimoire.Check.ValueCall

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
    (target : Option Place := none) (scalarArg := false) : CheckM Ty :=
  match e with
  | .int _ => pure .int
  | .bool _ => pure .bool
  | .str _ => throw CheckError.stringOutsidePrint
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
      let fit := if (findStruct prog f).isSome then Fit.init (.struct f) else .call
      let locs ← locationArgs prog sig.params args
      let ks ← callOrder (ownArgs prog args)
        (lateResolution prog (← get).resolved f <|> arityMisfit fit f sig.params.length args.length) locs
        (checkArgs prog fit f .call sig.params args sig.params.length args.length)
      finishCall prog asRef late f sig args ks
    | .error err =>
      match f, args, err with
      | rangeSnapshot, es, .unknownVariable _ =>
        checkRange prog .loop es (fun p _ => checkIndices prog p) (fun a _ => typeArg prog a)
          (fun a _ => checkExprAs prog false a)
      | rangeMore, [.place (.var x)], .unknownVariable _
      | rangeNext, [.place (.var x)], .unknownVariable _ =>
        checkCursor prog x (f == rangeNext)
      | "len", [e], .unknownVariable _ => lenCall prog args (typeArgs prog args) (match e with
        | .place p => do checkIndices prog p; readPlace prog p
        | e@(.list t es) =>
          if emptyFirst e then rejectAfter (typeArgs prog es) (.noMatchingInit .unknown)
          else if t matches .array .. then lenLiteral prog false es
          else checkExprAs prog false e
        | e => do checkExprAs prog (← locOf prog e).isSome e)
      | "len", _, .unknownVariable _ => lenCall prog args (typeArgs prog args) (pure .unknown)
      | "print", ps, .unknownVariable _ => do
        let ks ← deferMatch? (some fun _ => pure ()) (ownArgs prog ps) (printArgs prog ps)
        recheckPlaces prog ps ks
        recheckLiterals prog ps ks
        checkPrintMoves prog ps
        let _ ← finishGetterLoads prog ps .getters .noneType
        ps.forM (checkPrintLiteralDrops prog)
        pure .noneType
      | _, _, .missingMethod .. | _, _, .noMatchingInit .. | _, _, .ambiguousCall .. =>
        rejectAfter (typeArgs prog args) err
      | _, _, _ => throw err
  | .method p m args => do
    checkIndices prog p
    let t ← placeTy prog p
    match listInitElem t m, args with
    | some u, [e] => do
      readInitReceiver prog p
      checkListSource prog u true e (fun p _ => checkIndices prog p) (fun a _ => typeArg prog a)
        (fun a _ asRef => checkExprAs prog asRef a)
    | some u, args => do
      readInitReceiver prog p
      checkOperands prog args
      unless args.isEmpty do throw (CheckError.noMatchingMethod m)
      pure (.list u)
    | none, args => do
      let sig ← calledMethodSig prog t m args.length (typeArgs prog args)
      let r ← methodCall prog asRef p t m args sig (ownArgs prog args) fun fit =>
        checkArgs prog fit m (if t matches .struct _ then .call else .value) sig.params args sig.params.length args.length
      afterMethod prog t p m
      pure r
  | .unary op a => do
    rejectMisfit (unaryOperandMisfit prog op a (← operandTy prog a)) do
      discard (typeArg prog a); if let .list _ es := a then ownArgs prog es true
    let ta ← checkExprAs prog (op != .neg) a
    if op == .not && builtinTested ta then rejectFolded
    lift (methodUnaryTy prog op a ta)
  | original@(.binary op a b) | original@(.withDrops (.binary op a b) _ _ _) =>
    checkBinaryTemps prog original fun delayed right =>
      checkBinary prog op a b (typeArg prog a) (typeArg prog b) (checkExprAs prog · a delayed)
        (checkExprAs prog · b delayed) (fun r => match a with | .list _ es => ownArgs prog es r | _ => pure ())
        (fun fit prm => do let _ ← checkArg prog fit (binaryMethod op) prm .operand b) right
  | .list .unknown [] => throw (CheckError.invalidType .unknown)
  | .list .unknown (e :: es) => do
    let lit : CheckM Ty := do
      let u ← checkExprAs prog false e true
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
  | .list t es => typedFirst (ownArgs prog es) do
    let u ← literalElem prog (.init t) t es.length
    recheckLocs prog (literalElemLocs es
      (← checkArgs prog (.init t) (typeName t) .operand
        (es.map fun _ => ⟨.owned, "value", u⟩) es es.length es.length))
    loadLiteral prog late es t
  | .listInit u [e] => do
    rejectTypeName prog u
    checkListSource prog u false e (fun p _ => checkIndices prog p) (fun a _ => typeArg prog a)
      (fun a _ asRef => checkExprAs prog asRef a)
  | .listInit u args => do
    rejectTypeName prog u
    checkOperands prog args
    throw (CheckError.noMatchingInit (.list u))
  | .withDrops e pre early post =>
    checkCleanup prog e late target pre (early ++ post) (checkExprAs prog asRef e · target)
  | .temp x e => do
    if scalarArg && (e matches .list .int [_]) then checkExprAs prog asRef e false none true
    else checkTemp x (← checkExprAs prog asRef e)
  | .funRef f => funRefAt prog f target
  | .callValue t c args =>
    have := Ty.sizeOf_pos t
    checkValueCall prog asRef late t c args (checkExprAs prog false c) (typeArgs prog args)
      (ownArgs prog (c :: args)) (checkArgs prog .call valueCallee .call · (c :: args) · ·)
  termination_by (sizeOf e, 0)

/-- Checks a value that `print` writes in an expression. -/
def printArg (prog : Program) : Expr → CheckM Unit
  | .str _ => pure ()
  | .withDrops (inner@(.list ..)) _ _ _ => printArg prog inner
  | e => if unresolvedPrint e then throw (.typeMismatch .unknown .unknown) else do
    let t ← checkExprAs prog true e true
    unless printable t do throw (CheckError.notPrintable t)
  termination_by e => (sizeOf e, 4)

/-- Checks, and marks, the arguments of `print` used as a value. -/
def printArgs (prog : Program) : List Expr → CheckM (List Nat)
  | [] => pure []
  | e :: es => do
    printArg prog e
    pure ((← mark) :: (← printArgs prog es))
  termination_by es => (sizeOf es, 3)

/-- The type of the argument `e` of `range`, or of an element of one, as
the compiler types it before the form of `range` that fits: a place by
`typePlace`, a call by reference (#363), and `unknown` for a value that
holds a string or a `range` (`holdsStrOrRange`), without releases (#38).
For a subscript read late (`lateGetter`), unless it is read `atOnce`, what
its match makes in the tier of copies (`copyTier`) waits for the match of
the operation that takes it (#1398). -/
def typeArg (prog : Program) (e : Expr) (atOnce := false) : CheckM Ty :=
  match e with
  | .withDrops a .. => typeArg prog a atOnce
  | e =>
    if holdsStrOrRange prog e then do
      match e with
      | .call _ es | .list _ es => typeArgs prog es
      | .unary _ a => let _ ← typeArg prog a
      | .binary _ a b => do let _ ← typeArg prog a; let _ ← typeArg prog b
      | _ => pure ()
      pure .unknown
    else
      match e with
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
def ownArgs (prog : Program) (es : List Expr) (atOnce := false) : CheckM Unit :=
  match es with
  | [] => pure ()
  | .list _ es :: rest => do ownArgs prog es atOnce; ownArgs prog rest atOnce
  | .withDrops e .. :: rest => ownArgs prog (e :: rest) atOnce
  | e :: rest => do let _ ← typeArg prog e atOnce; ownArgs prog rest atOnce
  termination_by (sizeOf es, 2)

/-- Checks, in order, the elements `es` of a literal with no type expected,
after their own expressions are typed (#96). -/
def literalElems (prog : Program) : List Expr → CheckM Unit
  | [] => pure ()
  | e@(.list .unknown _) :: rest => do let _ ← checkExprAs prog false e; literalElems prog rest
  | _ :: rest => literalElems prog rest
  termination_by es => (sizeOf es, 3)

/-- Checks the elements `es` of a literal passed to `len`, the first by
`lenFirst`, the rest at its type (#341). -/
def lenLiteral (prog : Program) (late : Bool) : List Expr → CheckM Ty
  | [] => throw (CheckError.noMatchingInit .unknown)
  | e :: es => typedFirst (ownArgs prog (e :: es)) <| tierLast do
    let u ← lenFirst prog e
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

/-- Checks each of the arguments `args` of `List[u](…)` on its own: a place
is located, and any other expression checked, before the call is rejected. -/
def checkOperands (prog : Program) : List Expr → CheckM Unit
  | [] => pure ()
  | .place p :: args => do
    checkIndices prog p
    let _ ← placeTy prog p
    checkOperands prog args
  | e :: args => do
    let _ ← checkExprAs prog false e
    checkOperands prog args
  termination_by es => (sizeOf es, 2)

/-- Checks the index expressions of the place `p` (`indicesOf`). The
compiler types a place from its variable outward, the variable, then each
field and each subscript in turn, and each index once the place it
indexes is typed (#142, #227, #96 part 10, #335). A place through a
struct's getter, which has no type here (`throughGetter`), is not. -/
def checkIndices (prog : Program) (p : Place) : CheckM Unit := do
  indicesOf prog (!(← throughGetter prog p)) p
  termination_by (sizeOf p, 3)

/-- Checks the index expressions of the place `p`: each is an `Int`, and
one that Mojo computes when it compiles the program may not be negative,
nor, into an array or an `Int`, beyond its last element. Mojo locates `q` in `q[i]`
before it evaluates `i`, then subscripts it (`subscript`). When `typed`
holds, `q` is typed first, as a type that can be indexed. Each `q^` in `p`
needs `q` whole, and a value that `q^` could transfer. -/
def indicesOf (prog : Program) (typed : Bool) : Place → CheckM Unit
  | .var _ => pure ()
  | .field p _ => indicesOf prog typed p
  | .index p i => do
    indicesOf prog typed p
    (if typed then do
      let t ← placeTy prog p
      rejectMissingGetter prog (some t)
      let _ ← lift (indexedOf t) else pure () : CheckM Unit)
    let base ← operandTy prog (.place p)
    rejectMissingGetter prog base
    let k ← mark
    checkIndex prog base i
    subscript prog p k
    if let some k := (constInt i).map wrap then
      let n := fixedLength (← placeTy prog p)
      if k < 0 then
        let err := CheckError.negativeIndex (.index p i)
        if n.isSome then instThrow err else instRecord (.fail err)
      if let some n := n then
        if n ≤ k then instThrow (CheckError.constantIndexOutOfBounds (.index p i))
  | .transferred p => do
    requireOwnOrigin prog p
    indicesOf prog typed p
    let _ ← requireTransferable prog p
  termination_by p => (sizeOf p, 2)

/-- Checks the index `i` of a place of type `base`, an `Int`. An index of a
list or an array is an argument of `__getitem__`, which has several
overloads (`overloaded`). Elaboration names a temporary origin argument in
an index and destroys it there, as the compiler does (#377). A list index's
misfit comes first (`copyLastIfList`). -/
def checkIndex (prog : Program) (base : Option Ty) (i : Expr) : CheckM Unit :=
  let m := "__getitem__"
  if base.any (overloaded · m) then
    if i matches .place _ | .list .. | .str _ then
      copyLastIfList base do
        let _ ← checkArg prog (.overload m) m ⟨.read, "idx", .int⟩ .value i
    else resultCopyLast i (.overload m) .int (checkExprAs prog · i) (returnsRef prog i)
  else do expect .int (← checkExprAs prog false i)
  termination_by (sizeOf i, 4)

/-- Rejects `p^` when the value in `p` has no origin of its own
(`noOwnOrigin`), as the compiler does once it has typed `p` (#85, #119):
before it looks at what is initialized or invalidated, at a constant
index, or at the parameter `p^` is passed to. -/
def requireOwnOrigin (prog : Program) (p : Place) : CheckM Unit := do
  typePlace prog p
  if ← noOwnOrigin p then throw (CheckError.transferFromElement p)
  termination_by (sizeOf p, 1)

/-- Types the place `p` as the compiler does, from its variable outward,
each indexed place before its index, each index as
an `Int`, and each `q^` in it, but of an `Int` or a `Bool`, which is the
place `q`, as one that could transfer `q`, initialized or not. An index's
error of a later phase is not found in the type phase, so the transfer is
rejected first. -/
def typePlace (prog : Program) : Place → CheckM Unit
  | .var x => do let _ ← lookup x
  | .field p f => typeField prog p f (typePlace prog p)
  | .index p i => do
    typePlace prog p
    let t ← placeTy prog p
    rejectMissingGetter prog (some t)
    let _ ← lift (indexedOf t)
    checkIndex prog (some t) i
    let _ ← placeTy prog (.index p i)
  | .transferred p => do
    typePlace prog p
    unless byValueIn prog (← placeTy prog p) do
      if ← noOwnOrigin p then throw (CheckError.transferFromElement p)
      unless (← lookup (splitPlace p).1).access.canChange do
        throw (CheckError.transferFromBorrowed p)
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
    let l ← checkArg prog fit callee prm load (argChecked load e)
      (argRest load (misfitRest (ownArgs prog args) (checkArgs prog fit callee load prms args n m)))
    pure (l :: (← checkArgs prog fit callee load prms args n m))
  | _, _, n, m => throw (fit.misfit (CheckError.arityMismatch callee n m))
  termination_by _ args _ _ => (sizeOf args, 2)
  decreasing_by
    all_goals
      have h := sizeOf_argChecked_le load e
      simp only [List.cons.sizeOf_spec] at *
      apply Prod.Lex.left
      omega

/-- Checks one argument against `prm` and gives the places read late
with their mark. `rest` checks what follows (`argRest`). A string fits
no overload. A literal with no type holding an empty literal needs a
list or array (#341). Its written type is checked before its convention
(#367). For `extend`, even the literal's elements must fit the overload
(#907). -/
def checkArg (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) :
    Expr → (rest : Option (CheckError → CheckM Unit) := none) → CheckM (List Place × Nat)
  | .place p, rest => do
    checkIndices prog p
    deferMatch? rest (discard (typeArg prog (.place p))) (passPlaceArg prog fit callee prm p)
  | .list t es, rest => deferList? (!elementCallee callee) rest (ownArgs prog es) do
    rejectTypeName prog t
    passValue fit callee prm.conv
    let t' ← if t == .int && es.length != 1 then do
        rejectIntElems prog fit es (fun p _ => typePlace prog p) (fun a _ => checkExprAs prog false a)
        pure prm.ty
      else if t == .unknown && holdsEmpty (.list t es)
          && !(prm.ty matches .list _ | .array ..) then
        rejectEmpty fit callee prm.ty es (typeArgs prog es)
      else if !(t matches .list _ | .array ..) || fit matches .init _ then
        checkExprAs prog false (.list t es) load.retains none (load.borrowedBy prm)
      else do
        let elemFit := if fit matches .overload "extend" then fit else Fit.call
        let u ← literalElem prog elemFit t es.length
        recheckLocs prog (literalElemLocs es
          (← checkArgs prog elemFit (typeName t) .operand
            (es.map fun _ => ⟨.owned, "value", u⟩) es es.length es.length))
        loadLiteral prog load.retains es t
    expectLiteralArg fit callee prm.ty es t'
    let k ← mark
    pure (← nestedLocs prog (.list t es), k)
  | .transfer p, rest =>
    passTransferArg prog fit callee prm p (requireOwnOrigin prog p) (checkIndices prog p) rest
  | e, rest => passExprArg prog fit callee prm e (checkExprAs prog · e load.retains none
      (load.borrowedBy prm)) (pure ()) (discard (typeArg prog e)) rest
  termination_by e => (sizeOf e, 3)

end

end MojoGrimoire.Check
