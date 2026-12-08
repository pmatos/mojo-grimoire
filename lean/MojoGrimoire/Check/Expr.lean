import MojoGrimoire.Check.Binary
import MojoGrimoire.Check.Elems
import MojoGrimoire.Check.PrintDrops
import MojoGrimoire.Check.Printable
import MojoGrimoire.Check.Range

/-!
The checking of expressions and of the arguments of calls.

An expression is checked from left to right, as Mojo evaluates it, and the
state follows: a transfer `p^` leaves `p` uninitialized for what comes
after it (`Transfer`). Before a field or a method, `p^`
borrows `p`, which must be whole and could be transferred, and cannot be
changed through it; a method whose `self` is `var` takes it, once the
arguments are read. A place passed as an argument is passed by its
parameter's convention (`passPlace`), and so is a call that returns a
reference and is a located operand (`locOf`), passed to
a `read`, `mut` or `ref` parameter or to `len`: it is not copied, and it
stands for its origins. A place through the element of an `Int` passed
`mut` or `ref` is the temporary the compiler passes instead (#222). The operands read late, and the places that a call
changes, are checked as `Change` says. An argument that
does not fit is reported as `Fit` says, which also gives
the rules of literals, of `List[u](…)` and of its `range` argument; the
elements of some literals are checked as `MojoGrimoire.Check.Elems` says,
and the arguments of `range` as `MojoGrimoire.Check.Range` says. `print`,
used as a value, has type `None`. The checks of `Methods` and of `Compare` follow.
The binary checker owns the ordering of a comparison's misfit and the
copies of its literals (`MojoGrimoire.Check.Binary`, #338).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

mutual
/-- The type of the expression `e`. A string literal has no type here: it may
only be printed, which `checkPrint` checks. A call that returns a reference
gives the value it points to, which is copied implicitly, unless `asRef`
holds: then the reference itself is bound, by `ref`, and a place is read. -/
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
    let t ← readPlace prog p
    if copyingOf prog t == .none then throw (CheckError.notCopyable t)
    pure t
  | .call f args => do
    if let .place p :: rest := args then
      typeFirst prog f (typePlace prog p) (rest.attach.map fun ⟨a, _⟩ => (a, typeArg prog a))
    requireInPlace f args
    rejectCalledVar prog f (typeArgs prog args)
    match callSig prog f with
    | .ok sig =>
      let fit := if (findStruct prog f).isSome then Fit.init (.struct f) else .call
      let locs ← locationArgs prog sig.params args
      let ks ← callOrder (ownArgs prog args) (arityMisfit fit f sig.params.length args.length) locs
        (checkArgs prog fit f .call sig.params args sig.params.length args.length)
      finishCall prog asRef late f sig args ks
    | .error err =>
      match f, args, err with
      | "len", [e], .unknownFunction _ => lenCall prog args (typeArgs prog args) (match e with
        | .place p => do checkIndices prog p; readPlace prog p
        | e@(.list t es) =>
          if emptyFirst e then rejectAfter (typeArgs prog es) (.noMatchingInit .unknown)
          else if t matches .array .. then lenLiteral prog es
          else checkExprAs prog false e
        | e => do checkExprAs prog (← locOf prog e).isSome e)
      | "len", _, .unknownFunction _ => lenCall prog args (typeArgs prog args) (pure .unknown)
      | "print", ps, .unknownFunction _ => do
        let ks ← typedFirst (typeArgs prog ps) (printArgs prog ps)
        recheckPlaces prog ps ks
        recheckLiterals prog ps ks
        let _ ← finishGetterLoads prog ps .getters .noneType
        ps.forM (checkPrintLiteralDrops prog)
        pure .noneType
      | _, _, .missingMethod .. => rejectAfter (typeArgs prog args) err
      | _, _, _ => throw err
  | .method p m args => do
    checkIndices prog p
    let t ← placeTy prog p
    let sig ← calledMethodSig prog t m args.length (typeArgs prog args)
    let r ← methodCall prog asRef p t m args sig (ownArgs prog args) fun fit =>
      checkArgs prog fit m (if t matches .struct _ then .call else .value) sig.params args sig.params.length args.length
    if let .struct s := t then instCall prog (methodCallee s m)
    pure r
  | .unary op a => do
    rejectMisfit (unaryMisfit prog op (← operandTy prog a)) (do let _ ← typeArg prog a)
    let ta ← checkExprAs prog (op != .neg) a
    if op == .not && builtinTested ta then rejectFolded
    lift (methodUnaryTy prog op a ta)
  | original@(.binary op a b) | original@(.withDrops (.binary op a b) _ _ _) =>
    checkBinaryTemps prog original fun delayed right =>
      checkBinary prog op a b (typeArg prog a) (typeArg prog b) (checkExprAs prog · a delayed)
        (checkExprAs prog · b delayed) (match a with | .list _ es => ownArgs prog es | _ => pure ())
        (fun fit prm => do let _ ← checkArg prog fit (binaryMethod op) prm .operand b) right
  | .list .unknown [] => throw (CheckError.invalidType .unknown)
  | .list .unknown (e :: es) => do
    let lit : CheckM Ty := do
      let u ← checkExprAs prog false e true
      let t := Ty.array u (es.length + 1)
      unless declarableTy prog u do throw (typeError prog t)
      let k ← mark
      recheckLocs prog ((← firstElemLocs prog e, k) ::
        (← checkArgs prog .call "Array" .operand (es.map fun _ => ⟨.owned, "value", u⟩) es
          es.length es.length))
      finishGetterLoads prog (e :: es) .source t
    typedFirst (do ownArgs prog (e :: es); literalElems prog (e :: es)) (copyLast lit)
  | .list .int [e] => do expect .int (← checkExprAs prog false e scalarArg); pure .int
  | .list .int es => do
    rejectIntElems prog .call es (fun p _ => typePlace prog p) (fun a _ => checkExprAs prog false a)
    pure .int
  | .list t es => typedFirst (ownArgs prog es) do
    let u ← literalElem prog (.init t) t es.length
    recheckLocs prog (← checkArgs prog (.init t) (typeName t) .operand
      (es.map fun _ => ⟨.owned, "value", u⟩) es es.length es.length)
    finishGetterLoads prog es .source t
  | .listInit u [e] => do
    rejectTypeName prog u
    let t ← match e with
      | .place p => do
        checkIndices prog p
        iterableFits prog u (← placeTy prog p)
        readPlace prog p
      | .str _ => throw (CheckError.noMatchingInit (.list u))
      | e => do
        let t ← match e with
          | .list .unknown es => do
            iterableLiteralTy prog u (← checkIterableElems prog u
              (fun a _ => checkExprAs prog false a) es (Nat.le_refl _))
          | c@(.call f args) | c@(.withDrops (.call f args) _ _ _) =>
            if builtinRange prog f && (← findVar f).isNone then do
              endDrops prog (wrappedDrops c) (← rangeList prog u args.length
                (typeRangeArgs (fun a _ => typeArg prog a) true args (Nat.le_refl _))
                (readRangeArgs prog (fun p _ => checkIndices prog p)
                  (fun a _ => checkExprAs prog false a) args (Nat.le_refl _)))
            else do checkExprAs prog (← locOf prog c).isSome c
          | e => do checkExprAs prog (← locOf prog e).isSome e
        iterableFits prog u t
        pure t
    for q in ← changedArgs prog [⟨.ref, "iterable", t⟩] [e] do changePlace prog q
    pure (.list u)
  | .listInit u args => do
    rejectTypeName prog u
    checkOperands prog args
    throw (CheckError.noMatchingInit (.list u))
  | .withDrops e pre early post =>
    checkCleanup prog e late target pre (early ++ post) (checkExprAs prog asRef e · target)
  | .temp x e => do
    if scalarArg && (e matches .list .int [_]) then checkExprAs prog asRef e false none true
    else checkTemp x (← checkExprAs prog asRef e)
  termination_by (sizeOf e, 0)

/-- Checks a value that `print` writes in an expression. -/
def printArg (prog : Program) : Expr → CheckM Unit
  | .str _ => pure ()
  | .withDrops (inner@(.list ..)) _ _ _ => printArg prog inner
  | e => do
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
holds a string or a `range` (`holdsStrOrRange`), without releases (#38). -/
def typeArg (prog : Program) (e : Expr) : CheckM Ty :=
  match e with
  | .withDrops a .. => typeArg prog a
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
      | e => checkExprAs prog (callForm e) e
  termination_by (sizeOf e, 1)

/-- Types each of the expressions `es` (`typeArg`). -/
def typeArgs (prog : Program) : List Expr → CheckM Unit
  | [] => pure ()
  | e :: es => do let _ ← typeArg prog e; typeArgs prog es
  termination_by es => (sizeOf es, 2)

/-- Types the own expressions of the arguments `es` of a call, as the
compiler does before it matches them with the parameters (#89): a literal
by its elements, any other by `typeArg`, without the releases (#38). -/
def ownArgs (prog : Program) : List Expr → CheckM Unit
  | [] => pure ()
  | .list _ es :: rest => do ownArgs prog es; ownArgs prog rest
  | .withDrops e .. :: rest => ownArgs prog (e :: rest)
  | e :: rest => do let _ ← typeArg prog e; ownArgs prog rest
  termination_by es => (sizeOf es, 2)

/-- Checks, in order, the elements `es` of a literal with no type expected,
after their own expressions are typed (#96). -/
def literalElems (prog : Program) : List Expr → CheckM Unit
  | [] => pure ()
  | e@(.list .unknown _) :: rest => do let _ ← checkExprAs prog false e; literalElems prog rest
  | _ :: rest => literalElems prog rest
  termination_by es => (sizeOf es, 3)

/-- Checks the elements `es` of a literal passed to `len`, the first by
`lenFirst`, the rest at its type (#341). -/
def lenLiteral (prog : Program) : List Expr → CheckM Ty
  | [] => throw (CheckError.noMatchingInit .unknown)
  | e :: es => typedFirst (ownArgs prog (e :: es)) <| copyLast do
    let u ← lenFirst prog e
    let t := Ty.array u (es.length + 1)
    unless declarableTy prog u do throw (typeError prog t)
    let k ← mark
    recheckLocs prog ((← firstElemLocs prog e, k) ::
      (← checkArgs prog (.init t) "Array" .operand (es.map fun _ => ⟨.owned, "value", u⟩) es
        es.length es.length))
    pure t
  termination_by es => (sizeOf es, 3)

/-- The type of the first element `e` of a literal passed to `len`
(`lenLiteral`). -/
def lenFirst (prog : Program) : Expr → CheckM Ty
  | .list (.array ..) es => lenLiteral prog es
  | e => checkExprAs prog false e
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
indexes is typed (#142, #227, #96 part 10): so when the check fails with
an error of the type phase, `p` is typed in that order first
(`typePlace`, `typedFirst`), and an unknown variable or field, or a type
that cannot be indexed, comes before an index's error. A place through a
struct's getter, which has no type here (`throughGetter`), keeps the
index's error. -/
def checkIndices (prog : Program) (p : Place) : CheckM Unit :=
  typedFirst (do unless ← throughGetter prog p do typePlace prog p) (indicesOf prog p)
  termination_by (sizeOf p, 3)

/-- Checks the index expressions of the place `p`: each is an `Int`, and
one that Mojo computes when it compiles the program may not be negative,
nor, into an array or an `Int`, beyond its last element. Mojo locates `q` in `q[i]`
before it evaluates `i`, then subscripts it (`subscript`). Each `q^` in `p`
needs `q` whole, and a value that `q^` could transfer. -/
def indicesOf (prog : Program) : Place → CheckM Unit
  | .var _ => pure ()
  | .field p _ => indicesOf prog p
  | .index p i => do
    indicesOf prog p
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
    indicesOf prog p
    let _ ← requireTransferable prog p
  termination_by p => (sizeOf p, 2)

/-- Checks the index `i` of a place of type `base`, an `Int`. An index of a
list or an array is an argument of `__getitem__`, which has several
overloads (`overloaded`). A temporary origin argument in it is rejected
in the strict pass, since elaboration does not name it (`inIndex`, #377). -/
def checkIndex (prog : Program) (base : Option Ty) (i : Expr) : CheckM Unit :=
  let m := "__getitem__"
  inIndex do
  if base.any (overloaded · m) then
    if i matches .place _ | .list .. | .str _ then do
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
  | .field p f => do typePlace prog p; let _ ← placeTy prog (.field p f)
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
or a method is converted to its parameter's type. -/
def checkArgs (prog : Program) (fit : Fit) (callee : Name) (load : ArgLoad) :
    List Param → List Expr → Nat → Nat → CheckM (List (List Place × Nat))
  | [], [], _, _ => pure []
  | prm :: prms, e :: args, n, m => do
    let l ← checkArg prog fit callee prm load (argChecked load e)
    pure (l :: (← checkArgs prog fit callee load prms args n m))
  | _, _, n, m => throw (fit.misfit (CheckError.arityMismatch callee n m))
  termination_by _ args _ _ => (sizeOf args, 2)
  decreasing_by
    all_goals
      have h := sizeOf_argChecked_le load e
      simp only [List.cons.sizeOf_spec] at *
      apply Prod.Lex.left
      omega

/-- Checks the argument `e` of a call of `callee` of fit `fit`, passed to
the parameter `prm`, as `checkArgs` says, and gives the places it is read
from once every argument is evaluated, with how many changes were
recorded once it was checked. A string literal fits no overload, and a
literal with no type that is or holds an empty literal fits no parameter
but a list or an array, once its elements are typed (#341). -/
def checkArg (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) :
    Expr → CheckM (List Place × Nat)
  | .place p => do
    checkIndices prog p
    if (prm.conv == .mutable || prm.conv == .ref) && (← intElemBool prog p) then
      passIntElem prog fit prm p
    else do
      passPlace prog fit callee prm.conv prm.ty p
      pure ([p], ← mark)
  | .list t es => do
    passValue fit callee prm.conv
    let t' ← if t == .int && es.length != 1 then do
        rejectIntElems prog fit es (fun p _ => typePlace prog p) (fun a _ => checkExprAs prog false a)
        pure prm.ty
      else if t == .unknown && holdsEmpty (.list t es)
          && !(prm.ty matches .list _ | .array ..) then
        rejectAfter (typeArgs prog es) (fit.misfit (CheckError.typeMismatch prm.ty t))
      else if !(t matches .list _ | .array ..) || fit matches .init _ then
        checkExprAs prog false (.list t es) false none ((load matches .call) && prm.conv != .owned)
      else do
        let u ← literalElem prog .call t es.length
        recheckLocs prog (← checkArgs prog .call (typeName t) .operand
          (es.map fun _ => ⟨.owned, "value", u⟩) es es.length es.length)
        finishGetterLoads prog es .source t
    expectArg fit prm.ty t'
    let k ← mark
    pure (← nestedLocs prog (.list t es), k)
  | .transfer p => do
    if prm.conv == .out || prm.conv == .deinit then throw (CheckError.invalidConvention callee)
    if prm.conv == .mutable then do
      requireOwnOrigin prog p
      unless ← placeMutable p do throw (CheckError.transferFromBorrowed p)
      throw (fit.misfit (temporaryPassedMut callee))
    requireOwnOrigin prog p
    checkIndices prog p
    expectArg fit prm.ty (← requireTransferable prog p)
    let k ← mark
    pure ([], k)
  | e => passExprArg prog fit callee prm e (checkExprAs prog · e (!(load matches .value)) none ((load matches .call) && prm.conv != .owned)) (pure ())
  termination_by e => (sizeOf e, 3)

end

end MojoGrimoire.Check
