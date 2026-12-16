import MojoGrimoire.Check.Fit
import MojoGrimoire.Check.Transfer
import MojoGrimoire.Check.OwnedOrigin

/-!
Helpers for the checking of expressions (`MojoGrimoire.Check.Expr`):
lifting the program's tables into the checker, comparing types, the
result of a call that returns a reference, and passing a place to a parameter, which reads it by its convention: `read`
and `ref` pass the location, which must be initialized, `mut` also needs a
place the function may change, and `var` copies it implicitly
(`MojoGrimoire.Check.Transfer`). A misfit is reported as the call's fit
says (`MojoGrimoire.Check.Fit`). Each error has its phase
(`CheckError.phase`). An error of the instantiation phase, in an argument
of `range`, may be recorded instead of thrown (`lateErrors`), so that the
errors report in the compiler's order of passes (#121). What a call types before it reads its first argument is in
`typeFirst`. A place passed as an argument is passed by its parameter's
convention (`passPlace`), and so is a call that returns a reference and
is a located operand (`locOf`), passed to a `read`, `mut` or `ref`
parameter or to `len`: it is not copied, and it stands for its origins.
A place through the element of an `Int` passed `mut` or
`ref` is passed as the temporary the compiler passes (`passIntElem`), and
a `mut` one is rejected when a change of the call's own arguments
invalidated the `Int` it points into (`recheckIntElemArgs`, #222). A
module outside the mutual block of the checker of expressions is given
the checks of the expressions inside the ones it checks as `Below` says.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Lifts a result of the program's tables into the checker. -/
def lift {α : Type} (r : Except CheckError α) : CheckM α := StateT.lift r

/-- A check of each value of type `β` no larger than the expressions `r`,
giving an `α`. A module outside the mutual block of
`MojoGrimoire.Check.Expr` is given so the checks of the expressions and
places inside the expressions `r` that it checks, so that the recursion
still ends (#96). -/
abbrev Below (β α : Type) [SizeOf β] (r : List Expr) : Type :=
  (x : β) → sizeOf x ≤ sizeOf r → CheckM α

/-- Proves that a part of a value whose size the hypothesis `h` bounds,
such as an element of a list or the elements of a literal in it, is no
larger than that bound, for a check of `Below`. -/
macro "below_bound " h:ident : tactic => `(tactic| (subst_vars; simp at $h:ident ⊢; omega))

/-- Rejects unless the type `actual` is the type `expected`, or converts
to it (`fnConverts`). -/
def expect (expected actual : Ty) : CheckM Unit :=
  unless expected == actual || fnConverts actual expected do
    throw (CheckError.typeMismatch expected actual)

/-- Rejects unless the place `p` may be changed: not through `q^`. It
reports the error that `fit` gives when `p` is an argument. -/
def requireMutable (p : Place) (fit : Fit := .call) : CheckM Unit := do
  let v ← lookup (splitPlace p).1
  unless v.access.canChange && !throughTransfer p do
    throw (fit.misfit (CheckError.immutablePlace p))

/-- Records the value put into the hidden variable `x` by an elaborated
temporary expression. The slot is owned, empty and of the value's type.
After the store it may be read or destroyed. -/
def checkTemp (x : Name) (t : Ty) : CheckM Ty := do
  let v ← lookup x
  unless isTempName x && v.access == .owned do throw (CheckError.immutablePlace (.var x))
  expect v.ty t
  unless v.held.isEmpty do flowThrow (CheckError.duplicate x)
  setVar { v with uninit := [], moved := [], held := [[]], touched := [], pieces := [] }
  pure t

/-- The position of the phase `ph` in the order of phases. -/
def Phase.rank : Phase → Nat
  | .type => 0
  | .flow => 1
  | .inst => 2

/-- The phase that reports the error `e`: a constant index's is
instantiation's, a use of an uninitialized or invalidated value the flow
phase's, and any other the type phase's, but where the call site's phase
says otherwise, as for a literal of `Int`s of the wrong length
(`instThrow`). -/
def CheckError.phase : CheckError → Phase
  | .negativeIndex _ | .constantIndexOutOfBounds _ => .inst
  | .uninitializedUse _ | .invalidatedReference _ => .flow
  | _ => .type

/-- Runs `x`, and records an error of the instantiation phase that it
throws (`CheckError.phase`), or a nested literal's failed SIMD constraint,
`noMatchingInit` of `Int`, instead of throwing it. -/
def lateErrors (x : CheckM RangeArgs) : CheckM RangeArgs :=
  tryCatch x fun err =>
    if err.phase == .inst then pure { index := some err }
    else if err == .noMatchingInit .int then pure { literal := true }
    else throw err

/-- The type of a call of signature `sig`, with the arguments `args`. A
call that returns a reference, used as a value, copies the value it points
to implicitly, unless `asRef` holds. An argument through the element of an
`Int` passed to a parameter that the origin names is a temporary (#222):
its value is copied there, and the reference points into the temporary,
which is left out of the origins (`locOfAs`). A reference returned through
a `var` parameter, used as a value, or through a temporary passed to one,
points into a value the call consumed (`deadUse`, #888). -/
def refResult (prog : Program) (asRef : Bool) (sig : Signature) (args : List Expr) :
    CheckM Ty := do
  if sig.origin.isSome && !asRef then requireImplicitCopy prog sig.result
  if sig.ownedOrigin && (!asRef || ownedTemp sig args) then flowThrow (deadUse sig args)
  pure sig.result

/-- Checks the value `e`, given `check`, which checks it as a value
(`false`) or by reference, uncopied (`true`), and then that its type is
`t`, else the misfit that `fit` reports (`expectArg`). The compiler
reports the implicit copy of the value that a call returns a reference to
(`refResult`) only once the type fits, so when the check of a call or a
method call as a value reports that copy, `e` is checked again from the
same state by reference, and a type that does not fit comes first. Every
other error of `e`, its other copies included, comes before the misfit,
as in a subscript's index (#356) and an argument (#363). `e` is checked again only when `retry`
holds, which `returnsRef` decides from the callee's signature alone. -/
def resultCopyLast (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty)
    (retry : CheckM Bool := pure true) : CheckM Unit := do
  expectArg fit t (← tryCatch (check false) fun err => do
    if err matches .implicitCopy _ && e matches .call .. | .method .. then
      if ← retry then expectArg fit t (← tryCatch (check true) fun _ => throw err)
    throw err)

/-- Whether `e` is a call or a method call that may return a reference, as
its signature says, leaving the state as it was. Only then can checking `e`
by reference differ from checking it as a value (`refResult`), so a
nested index is not checked again at each level (#356). -/
def returnsRef (prog : Program) : Expr → CheckM Bool
  | .call f _ => pure ((callSig prog f).toOption.any (·.origin.isSome))
  | .method p m args => do
    let s ← get
    let r ← tryCatch (do
      let t ← placeTy prog p
      pure ((methodSig prog t m args.length).toOption.any (·.origin.isSome)))
      fun _ => pure true
    set s
    pure r
  | _ => pure false

/-- Checks the value `e` as `resultCopyLast` does, but with any value's
copy after its misfit, such as of a place or of a literal's element
(`copyLast`, #96 part 11), as an initial value is checked
(`checkInitValue`). -/
def misfitFirst (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty) :
    CheckM Unit :=
  copyLast (resultCopyLast e fit t check)

/-- Rejects the place `p` through the element of an `Int` as `notAList`,
as before #127, where the model cannot yet give the compiler's result. The
indices are checked first by `check`, with every check on (`allChecks`),
as before, but for a constant out of an `Int`'s range, which comes after.
Unless an outer check requires every check, leave a later error to its
phase. In an index `noMatchingInit .int` may come from the literal's
SIMD constraint (`rejectIntLiteral`, #822). Leave it to the ordinary
index check, which still reports a type error immediately. -/
def rejectIntElem (prog : Program) (p : Place) (check : CheckM Unit) : CheckM Unit := do
  unless ← intIndexed prog p do return
  let s0 ← get
  let later ← tryCatch (do modify ({ · with allChecks := true }); check; pure false) fun e => do
    if let .constantIndexOutOfBounds (.index q _) := e then
      if (← placeTy prog q) == .int then throw (CheckError.notAList .int)
    if !s0.allChecks && (s0.phase.rank < e.phase.rank ||
        (e == .noMatchingInit .int && s0.phase != .inst)) then pure true else throw e
  modify ({ · with allChecks := s0.allChecks })
  unless later do throw (CheckError.notAList .int)

/-- The body that a call of `f` instantiates, if it has one: the function
`f`, the `__init__` that the struct `f` declares, or the method that
`f` names (`methodCallee`). -/
def calleeBody (prog : Program) (f : Name) : Option Name :=
  if (findFun prog f).isSome then some f
  else if let some sd := findStruct prog f then sd.init.map fun _ => methodCallee f "__init__"
  else (calleeMethod f).map fun (s, m, _) => methodCallee s m

/-- Records the call of the body `f` instantiates (`calleeBody`), in the
instantiation phase. -/
def instCall (prog : Program) (f : Name) : CheckM Unit := do
  unless (← get).phase == .inst do return
  if let some b := calleeBody prog f then instRecord (.call b)

/-- The destructor that destroying a value of type `t` calls: the
`__deinit__` that its struct declares, or else the one that the compiler
synthesizes, `__del__`, which destroys its fields; for a list or an array,
its elements'. -/
def destructorOf (prog : Program) : Ty → Option Name
  | .struct s => some (methodCallee s
      (if ((findStruct prog s).bind (·.deinit)).isSome then "__deinit__" else "__del__"))
  | .list u | .listIter u .consuming | .array u _ => destructorOf prog u
  | _ => none

/-- Records the call of the destructor that destroying the value in `p`
makes (`destructorOf`), in the instantiation phase. -/
def dropCall (prog : Program) (p : Place) : CheckM Unit := do
  unless (← get).phase == .inst do return
  if let some d := destructorOf prog (← placeTy prog p) then instRecord (.call d)

/-- Checks the place `p` through the element of an `Int`, `k[i]`, passed
to the `mut` or `ref` parameter of `prm` (#222). The compiler passes a
temporary, which it reads with `__getitem__`: the value is initialized and
has the parameter's type. A `mut` temporary is always mutable, so `p`
itself must be, for the `__setitem__` that writes the temporary back; and
it is read again once every argument is evaluated, and once more after the
call's own changes, since it holds a reference into the `Int`'s base
location. A `ref` temporary is an immutable copy, and no location. -/
def passIntElem (prog : Program) (fit : Fit) (prm : Param) (p : Place) :
    CheckM (List Place × Nat) := do
  expectArg fit prm.ty (← readPlace prog p)
  if prm.conv == .mutable then do
    requireMutable p fit
    pure ([p], ← mark)
  else pure ([], ← mark)

/-- Rejects a `mut` argument through the element of an `Int`, `k[i]`, that
a change of the call's own arguments invalidated (#222): the temporary
holds a location in the `Int`'s base, and the call changes the base when
it is passed `mut`. A `ref` temporary is a copy, and no location. -/
def recheckIntElemArgs (prog : Program) (prms : List Param) (args : List Expr)
    (marks : List (List Place × Nat)) : CheckM Unit :=
  match prms, args, marks with
  | prm :: prms, a :: args, (_, k) :: marks => do
    if prm.conv == .mutable then
      if let .place p := a then
        if ← intElemBool prog p then requireUnchanged prog p k
    recheckIntElemArgs prog prms args marks
  | _, _, _ => pure ()

/-- The re-check has ended: no parameter is left to check a `mut` element
argument against. -/
theorem recheckIntElemArgs_params_nil (prog : Program) (args : List Expr)
    (marks : List (List Place × Nat)) : recheckIntElemArgs prog [] args marks = pure () := rfl

/-- The re-check has ended: no argument is left. -/
theorem recheckIntElemArgs_args_nil (prog : Program) (prm : Param) (prms : List Param)
    (marks : List (List Place × Nat)) : recheckIntElemArgs prog (prm :: prms) [] marks = pure () := rfl

/-- The re-check has ended: no mark is left. -/
theorem recheckIntElemArgs_marks_nil (prog : Program) (prm : Param) (prms : List Param)
    (a : Expr) (args : List Expr) : recheckIntElemArgs prog (prm :: prms) (a :: args) [] = pure () := rfl

/-- The step of the re-check for a place argument: a `mut` element of an
`Int` must not have changed since its mark. -/
theorem recheckIntElemArgs_place (prog : Program) (prm : Param) (prms : List Param) (p : Place)
    (loc : List Place) (k : Nat) (args : List Expr) (marks : List (List Place × Nat)) :
    recheckIntElemArgs prog (prm :: prms) (.place p :: args) ((loc, k) :: marks) = (do
      if prm.conv == .mutable then
        if ← intElemBool prog p then requireUnchanged prog p k
      recheckIntElemArgs prog prms args marks) := by
  simp only [recheckIntElemArgs]

/-- The step of the re-check for an argument that is no place. -/
theorem recheckIntElemArgs_other (prog : Program) (prm : Param) (prms : List Param) (a : Expr)
    (loc : List Place) (k : Nat) (args : List Expr) (marks : List (List Place × Nat))
    (notPlace : ∀ p, a ≠ .place p) :
    recheckIntElemArgs prog (prm :: prms) (a :: args) ((loc, k) :: marks) =
      recheckIntElemArgs prog prms args marks := by
  cases a <;> first | exact absurd rfl (notPlace _) | (simp only [recheckIntElemArgs]; split <;> rfl)

/-- Whether every index in the place `p` is an integer constant or a
variable, which evaluating twice cannot change. -/
def plainIndices : Place → Bool
  | .var _ => true
  | .field p _ | .transferred p => plainIndices p
  | .deref .. => false
  | .index p i => plainIndices p && ((constInt i).isSome || i matches .place (.var _))

/-- Passes the place `p` to a parameter of convention `c` and type `t`, of
a call of fit `fit`. A `var` or `deinit` parameter takes a copy, a `mut`
one borrows the place as a value that may change, a `read` or `ref` one
reads it, and an `out` one takes no place. A `mut` parameter is given a
place that may change before its type is matched: an immutable place of
the wrong type is `immutablePlace`, as the compiler reports it (#884).
A `mut` or `ref` parameter binds the place whatever the names of the
parameters of functions in its type (`expectBound`); a `read` one, as a
copy does, converts only the names of a function's own parameters
(`expectArg`). -/
def passPlace (prog : Program) (fit : Fit) (callee : Name) (c : Conv) (t : Ty) (p : Place) :
    CheckM Unit := do
  match c with
  | .read => expectArg fit t (← readPlace prog p)
  | .ref => expectBound fit t (← readPlace prog p)
  | .mutable => do
    let u ← readPlace prog p
    requireMutable p fit
    expectBound fit t u
  | .owned | .deinit => expectArg fit t (← copyPlace prog p)
  | .out => throw (CheckError.invalidConvention callee)

/-- The places a place passed to a parameter passes: through the element
of an `Int`, `k[i]`, passed `mut` or `ref`, the temporary the compiler
passes (`passIntElem`, #222), and otherwise at the parameter's convention,
read from late as itself. -/
def passPlaceArg (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (p : Place) :
    CheckM (List Place × Nat) :=
  if prm.conv == .mutable || prm.conv == .ref then do
    if ← intElemBool prog p then passIntElem prog fit prm p
    else do
      passPlace prog fit callee prm.conv prm.ty p
      pure ([p], ← mark)
  else do
    passPlace prog fit callee prm.conv prm.ty p
    pure ([p], ← mark)

/-- What the compiler types of a call of `f` before it reads its first
argument, a place: `recv` types that place, and `rest` the other
arguments. The receiver of an in-place method that inference made is
typed first, its indices included. A subscript `p[i]` of a struct, which
inference makes the call `S.__getitem__(p, i)`, has its index typed
against the getter's parameter first, as any subscript's is
(`checkIndex`), so that an unknown name or a type that does not fit in it
is reported before a use of `p` moved or uninitialized (#191), and so is
an implicit copy in the index, or of a place it passes to a `var`
parameter, which the compiler reports after the types. While copies are
not checked (`copyChecks`), neither that copy nor a conversion
that only a function name permits counts (`expectArg`), and a function's name converts as `nameConverts`
says (#1398). Errors of a later pass do not count there, nor an index with no type here, such as a
literal of `Int`s of the wrong length or of elements that do not fit, which
the call reports later. The
state is left as it was. -/
def typeFirst (prog : Program) (f : Name) (recv : CheckM Unit) (rest : List (Expr × CheckM Ty)) :
    CheckM Unit := do
  let s0 ← get
  if inPlaceCallee f then inTypePhase recv
  else if let (some (_, "__getitem__", false), .ok sig) := (calleeMethod f, callSig prog f) then
    try inTypePhase do
      for (prm, a, t) in sig.params.drop 1 |>.zip rest do
        let ty ← tryCatch t fun err => do
          unless a matches .list .. && err matches .noMatchingInit _ do throw err
          pure .unknown
        unless ty == .unknown || a matches .funRef _ && nameConverts ty prm.ty do
          expectArg .call prm.ty ty
          if (← get).copyChecks && prm.conv == .owned && a matches .place _ &&
              copyingOf prog ty != .implicit then
            throw (CheckError.implicitCopy ty)
    catch err => unless err matches .noMatchingInit .int do throw err
  set s0

/-- How a caller obtains an argument. An ordinary call retains an operand,
including a borrowed integer literal. Collection literals retain their
plain operands. A built-in list method retains its operands too, but
borrows no integer literal. A literal `assigned` by a subscript assignment
is built at once, as the value of a declaration is (#1421). -/
inductive ArgLoad where
  | call | operand | value | assigned

/-- Whether a call borrows the argument it obtains as `load` for `prm`: an
ordinary call's argument passed to a parameter that does not own it, so
that a one-element literal of `Int`s in it is a borrowed integer literal. -/
def ArgLoad.borrowedBy (load : ArgLoad) (prm : Param) : Bool :=
  (load matches .call) && prm.conv != .owned && prm.conv != .deinit

mutual
/-- The places that the `withDrops` in the place `p` destroy, in order. -/
def placeDrops : Place → List Place
  | .var _ => []
  | .field p _ => placeDrops p
  | .index p i => placeDrops p ++ exprDrops i
  | .deref _ e => exprDrops e
  | .transferred p => placeDrops p

/-- The places that the `withDrops` in the expression `e` destroy, in the
order in which elaboration destroys them: an operation's operands' first,
then those destroyed before it is performed, then after. -/
def exprDrops : Expr → List Place
  | .place p | .transfer p | .copy p => placeDrops p
  | .call _ args | .list _ args | .listInit _ args => exprsDrops args
  | .method p _ args => placeDrops p ++ exprsDrops args
  | .unary _ a => exprDrops a
  | .binary _ a b => exprDrops a ++ exprDrops b
  | .withDrops e pre early post => exprDrops e ++ pre ++ early ++ post
  | .temp _ e => exprDrops e
  | .callValue _ c args => exprDrops c ++ exprsDrops args
  | .int _ | .bool _ | .str _ | .funRef _ => []

/-- The places that the `withDrops` in the expressions `es` destroy. -/
def exprsDrops : List Expr → List Place
  | [] => []
  | e :: es => exprDrops e ++ exprsDrops es
end

end MojoGrimoire.Check
