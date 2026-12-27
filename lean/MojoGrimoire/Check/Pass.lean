import MojoGrimoire.Core.MadeCopies
import MojoGrimoire.Check.InstCalls
import MojoGrimoire.Check.SetterIndex
import MojoGrimoire.Check.Transfer
import MojoGrimoire.Check.OwnedOrigin
import MojoGrimoire.Check.LoadOrder
import MojoGrimoire.Check.LibraryForeign
import MojoGrimoire.Check.ViewConversions

/-!
Helpers for the checking of expressions (`MojoGrimoire.Check.Expr`):
lifting the program's tables into the checker, comparing types, the
result of a call that returns a reference, and passing a place to a parameter by its convention: `read`
and `ref` pass the location, which must be initialized, `mut` needs one
the function may change, and `var` copies it
(`MojoGrimoire.Check.Transfer`). A misfit is reported as the call's fit
says (`MojoGrimoire.Check.Fit`). Each error has its phase
(`CheckError.phase`). An error of the instantiation phase, in an argument
of `range`, may be recorded instead of thrown (`lateErrors`), to keep the
compiler's order of passes (#121). What a call types before its first argument is in
`typeFirst`. A place passed as an argument is passed by its parameter's
convention (`passPlace`), and so is a call that returns a reference and
is a located operand (`locOf`), passed to a `read`, `mut` or `ref`
parameter or to `len`: it is not copied.
A place through the element of an `Int` passed `mut` or
`ref` is passed as a temporary (`passIntElem`), and
a `mut` one is rejected when a change of the call's own arguments
ended the `Int` it points into (`recheckIntElemArgs`, #222). A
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
such as an element of a list, is no larger than that bound (`Below`). -/
macro "below_bound " h:ident : tactic => `(tactic| (subst_vars; simp at $h:ident ⊢; omega))

/-- Rejects unless the type `actual` is the type `expected`, or converts
to it (`converts`). -/
def expect (expected actual : Ty) : CheckM Unit :=
  unless expected == actual || converts actual expected do
    throw (CheckError.typeMismatch expected actual)

/-- Records the value put into the hidden variable `x` by a temporary
expression: the slot is owned, empty and of the value's type. -/
def checkTemp (x : Name) (t : Ty) : CheckM Ty := do
  let v ← lookup x
  unless isTempName x && v.access == .owned do throw (CheckError.immutablePlace (.var x))
  -- The pointer that a call gives points to what the call was passed.
  let v := if samePointers v.ty t then { v with ty := t } else v
  expect v.ty t
  unless v.held.isEmpty || isPointer t do flowThrow (CheckError.duplicate x)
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

/-- Checks the index `i` of a number, given `check`, which checks it as a value
(`false`) or by reference (`true`), and that it is an `Int`: a place of
another type, or a literal of such places, is that misfit before it is a copy
(#1596). -/
def placeCopyLast (i : Expr) (check : Bool → CheckM Ty) : CheckM Unit := do
  expect .int (← tryCatch (check false) fun err => do
    if err matches .implicitCopy _ then
      match i with
      | .place _ => expect .int (← check true)
      | .list _ es => if es.all (· matches .place _) then throw (.typeMismatch .int .unknown)
      | _ => pure ()
    throw err)

/-- Whether `e` is a call that may return a reference, as its signature says.
Only then can checking `e` by reference differ from checking it as a value
(`refResult`), so a nested index is not checked again at each level (#356). -/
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

/-- Checks a range element or an integer lane `k[i]` passed to a `mut`
or `ref` parameter (#222, #239). A range element cannot be passed `mut`.
For an integer lane the compiler passes a
temporary, which it reads with `__getitem__`: the value is initialized and
has the parameter's type. `p` itself must be mutable only when `__setitem__` writes a `mut` temporary
back (`recheckBack`); it is read again once every argument is evaluated, and after the
call's changes, since it holds a reference into the `Int`'s base. A `ref` temporary is an immutable copy, and no location. -/
def passIntElem (prog : Program) (fit : Fit) (prm : Param) (p : Place) :
    CheckM (List Place × Nat) := do
  let actual ← readPlace prog p
  let checkType := expectArg fit prm.ty actual
  if prm.conv == .mutable then do
    requireLane prog p fit checkType
    pure ([p], ← mark)
  else do
    checkType
    pure ([], ← mark)

/-- Whether the argument `a`, passed `mut`, is stored back once the call is
done, reading again what it read when it was passed (#1582): the element of
an `Int`, `k[i]`, or a subscript read late whose setter stores it, not one
whose getter returns a reference that the call changes in place. -/
def storedBack (prog : Program) : Expr → CheckM Bool
  | .place p => intElemBool prog p
  | .call g _ | .withDrops (.call g _) .. => pure (lateGetter prog g && !refElement prog g)
  | _ => pure false

/-- The step of `recheckIntElemArgs` for a `mut` argument `a` stored back,
read from `locs` once `k` changes were recorded. The element of an `Int` that is
immutable, a late subscript whose receiver `q` is, or one that its setter takes `mut`
and may not change (`requireMutableIndices`), is rejected only
when its setter is called, once the call matches (#1582). Then
what it reads again must be readable, not moved by the
call or invalidated by a change of its own arguments. -/
def recheckBack (prog : Program) (a : Expr) (locs : List Place) (k : Nat) : CheckM Unit := do
  match a with
  | .call g as@(.place q :: _) | .withDrops (.call g as@(.place q :: _)) .. =>
    requireMutableArg prog q .call
    if let some (s, gps, sps) := setterParams? prog g then
      requireMutableIndices prog g s gps.tail sps.tail as.tail
  | .place p => requireMutable p
  | _ => pure ()
  locs.forM fun p => do
    requireReadable prog p
    requireUnchanged prog p k

/-- Rejects a `mut` argument stored back (`storedBack`) whose receiver is
immutable or that reads a place that the call left uninitialized or that a
change of the call's own arguments invalidated, all those it read when it
was passed (`recheckBack`, #222, #1582): the base of the element of an
`Int`, which holds its location, and what its index reads, which it reads
again, as the receiver and index of a subscript read late are. A `ref`
temporary is a copy, and no location. -/
def recheckIntElemArgs (prog : Program) (prms : List Param) (args : List Expr)
    (marks : List (List Place × Nat)) : CheckM Unit :=
  match prms, args, marks with
  | prm :: prms, a :: args, (locs, k) :: marks => do
    if prm.conv == .mutable then
      if ← storedBack prog a then recheckBack prog a locs k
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

/-- The step of the re-check for a place argument: a `mut` element of
an `Int` must be able to change, and what it read must not have changed since its mark. -/
theorem recheckIntElemArgs_place (prog : Program) (prm : Param) (prms : List Param) (p : Place)
    (loc : List Place) (k : Nat) (args : List Expr) (marks : List (List Place × Nat)) :
    recheckIntElemArgs prog (prm :: prms) (.place p :: args) ((loc, k) :: marks) = (do
      if prm.conv == .mutable then
        if ← intElemBool prog p then
          requireMutable p
          loc.forM fun q => do
            requireReadable prog q
            requireUnchanged prog q k
      recheckIntElemArgs prog prms args marks) := by
  simp only [recheckIntElemArgs, storedBack, recheckBack, bind_assoc]

/-- The step of the re-check for an argument that is neither a place nor a
call, wrapped or not. -/
theorem recheckIntElemArgs_other (prog : Program) (prm : Param) (prms : List Param) (a : Expr)
    (loc : List Place) (k : Nat) (args : List Expr) (marks : List (List Place × Nat))
    (notPlace : ∀ p, a ≠ .place p) (notCall : ∀ g es, a ≠ .call g es)
    (notWrapped : ∀ g es pre early post, a ≠ .withDrops (.call g es) pre early post) :
    recheckIntElemArgs prog (prm :: prms) (a :: args) ((loc, k) :: marks) =
      recheckIntElemArgs prog prms args marks := by
  have hs : storedBack prog a = pure false := by
    unfold storedBack; split
    · exact absurd rfl (notPlace _)
    · exact absurd rfl (notCall _ _)
    · exact absurd rfl (notWrapped _ _ _ _ _)
    · rfl
  simp only [recheckIntElemArgs, hs]; split <;> simp

/-- The type `u` of the place `p` where a parameter takes one of the type `t` by reference:
a view whose type names its origin is a view as any other there, and the other way round
(`Located.passedTy`). -/
def shownAs (prog : Program) (t u : Ty) (p : Place) : CheckM Ty := do
  if isView t && isHeldView u then pure (heldViewTy (match u with | .listIter v _ => v | v => v))
  else if isHeldView t && isView u then
    pure ((exprTyAt prog (scopeOrigins prog (← get).vars) (.method p viewHeld [])).getD u)
  else pure u

/-- Passes the place `p` to a parameter of convention `c` and type `t`, of
a call of fit `fit`. A `var` or `deinit` parameter takes a copy, a `mut`
one borrows the place as a value that may change, a `read` or `ref` one
reads it, and an `out` one takes no place. `T(copy=x)` copies `x` explicitly. A `mut` parameter is given a
place that may change before its type is matched: an immutable place of
the wrong type is `immutablePlace`, as the compiler reports it (#884).
A `mut` or `ref` parameter binds the place whatever the names of the
parameters of functions in its type (`expectBound`); a `read` one, as a
copy does, converts only the names of a function's own parameters
(`expectArg`). -/
def passPlace (prog : Program) (fit : Fit) (callee : Name) (c : Conv) (t : Ty) (p : Place) :
    CheckM Unit := do
  match c with
  | .read => expectArg fit t (← readPassed prog callee p)
  | .ref => expectBound prog fit t (← shownAs prog t (← readPassed prog callee p) p)
  | .mutable => do
    let u ← readPassed prog callee p
    requirePassedMut prog callee u p fit
    expectBound prog fit t (← shownAs prog t u p)
  | .owned | .deinit => expectArg fit t (← if isCopyMaker callee then do requireCopyable prog (← readPlace prog p) else copyPlace prog p)
  | .out => throw (CheckError.invalidConvention callee)

/-- The places a place passed to a parameter passes: through the element
of an `Int`, `k[i]`, passed `mut` or `ref`, the temporary the compiler
passes (`passIntElem`, #222), and otherwise at the parameter's convention,
read from late as itself (`lateLocs`). The getter of an element of an `Int`
reads the places in its index late too, passed `mut` in its turn among the
plain places (#1582). -/
def passPlaceArg (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (p : Place) :
    CheckM (List Place × Nat) :=
  if prm.conv == .mutable || prm.conv == .ref then do
    if ← intElemBool prog p then
      let (ps, k) ← passIntElem prog fit prm p
      let .index _ i := p | pure (ps, k)
      pure (ps ++ (← lateLocs prog i).filter (!dropCovered i ·), k)
    else do
      passPlace prog fit callee prm.conv prm.ty p
      pure ([p], ← mark)
  else do
    passPlace prog fit callee prm.conv prm.ty p
    if literalOnly callee prm then discard (staticArg callee prm (← placeTy prog p))
    pure (← lateLocs prog (.place p), ← mark)

/-- The places that the argument `e`, located at `os`, is read from once every argument is evaluated. A
subscript read `late` is looked up only then (`lateGetter`), so a change that an argument after it makes
ends no reference that it gives: `f(d[k], g(d))` runs `g` first. -/
def passedLocs (prog : Program) (e : Expr) (os : List Place) (late : Bool) : CheckM (List Place) :=
  if late && getterCall prog e then lateLocs prog e else viewedLocs prog e os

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
the call reports later, nor a misfit when the getter takes another number of
arguments, which the call reports (#1537). The state is left as it was. -/
def typeFirst (prog : Program) (f : Name) (recv : CheckM Unit) (rest : List (Expr × CheckM Ty)) :
    CheckM Unit := do
  let s0 ← get
  if inPlaceCall f then inTypePhase recv
  else if let (some _, .ok sig) := (pairedCallee setterFor f, callSig prog f) then
    try inTypePhase do
      for (prm, a, t) in sig.params.drop 1 |>.zip rest do
        let ty ← tryCatch t fun err => do
          unless a matches .list .. && err matches .noMatchingInit _ do throw err
          pure .unknown
        unless ty == .unknown || sig.params.length != rest.length + 1 || viewsList ty prm.ty || a matches .funRef _ && nameConverts ty prm.ty do
          -- What the origins in the two types are is known only once the call is (#1820).
          unless alikeButOrigins ty prm.ty do expectArg (calleeFit f) prm.ty ty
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

end MojoGrimoire.Check
