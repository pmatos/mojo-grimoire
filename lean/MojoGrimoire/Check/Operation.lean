import MojoGrimoire.Check.Steps

/-!
The order of the errors of an operation, and the operations whose late
getters wait for them (`operation`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Checks an operation: evaluates its operands by `operands`, with
`slotted` set, then runs `finish` on what they give. The changes that its
late getters defer start at the mark it sets (`slotFrom`). `finish` makes
them, as every operation's last step does (`settleOperands`,
`recordCall`), so that none waits past it. A getter that raises where nothing
may (`owed`) is an error no later than at the end of the outermost operation. -/
def operation {α β : Type} (operands : CheckM α) (finish : α → CheckM β) : CheckM β := do
  let s ← get
  set { s with slotted := true, slotFrom := s.deferred.size, owed := false }
  let a ← operands
  modify ({ · with slotted := s.slotted })
  let b ← finish a
  unless s.slotted do rejectOwed
  modify fun t => { t with slotFrom := s.slotFrom, owed := s.owed || t.owed }
  pure b

/-- Checks the literal `lit`, the argument of `callee` for `prm`, by `x`,
which gives the places it reads late and their mark. Taken in its turn
(`argTurn`), it is built then: once its elements are checked, the
steps of its building are (`settleSteps`), and the changes of the late
getters among them are made, as a nested call makes its own, before the
operands after it are located; it reads no place late then. -/
def turnLiteral (prog : Program) (callee : Name) (prm : Param) (lit : Expr)
    (x : CheckM (List Place × Nat)) : CheckM (List Place × Nat) :=
  if argTurn prog callee (some prm) lit != .late then
    operation x fun _ => do
      settleOperands prog .getters [lit]
      pure ([], ← mark)
  else x

/-- Rejects with `err`, found from the types of operands, once `typing`
has typed them in the type phase (`inTypePhase`): an error inside an operand, which the
compiler finds as it types it, comes first. -/
def rejectAfter {α : Type} (typing : CheckM Unit) (err : CheckError) : CheckM α := do
  inTypePhase typing
  throw err

/-- Whatever a misfit of a call whose `typing` types its arguments, once
they are typed: it runs `typing` in the type phase, so that an error it
finds comes first, and then throws the misfit; no misfit runs nothing. -/
def rejectMisfit (misfit : Option CheckError) (typing : CheckM Unit) : CheckM Unit :=
  match misfit with
  | some err => rejectAfter typing err
  | none => pure ()

/-- Checks the arguments of a call by `check`, in the compiler's order
(#89, #96 part 9, #335). A wrong number of arguments, `arity`, comes once
`typing` has typed their own expressions (`rejectMisfit`). `check` then
checks each argument in turn, the receiver first, and puts its errors in
the compiler's order (`deferMatch`): an error inside an argument's own
expression first, then a misfit of a match, then an implicit copy. Last,
the locations `locs` that the arguments pass, found before they were
checked, must not alias a mutable one (`checkExclusive`). The call is an
operation (`operation`), and `finish` runs on what `check` gives. -/
def callOrder {α β : Type} (typing : CheckM Unit) (arity : Option CheckError)
    (locs : List PassedLoc) (check : CheckM α) (finish : α → CheckM β) : CheckM β :=
  operation (do rejectMisfit arity typing; let r ← check; checkExclusive locs; pure r) finish

/-- Rejects a slice of a value of type `t` that has no method for it
(#1225), once `typing` has typed its parts: an array, a view and a deque have other getters, so
`noMatchingMethod`, a slice is no index of a tuple, a number or a vector, and no key of a dictionary, `typeMismatch`, and any
other value takes no slice, `notAList`. -/
def rejectSliceReceiver (t : Ty) (m : Name) (typing : CheckM Unit) : CheckM Unit :=
  if (sliceOf m).isSome then
    rejectAfter typing
      (if t matches .array .. | .listIter _ (.view _) || isDequeTy t then .noMatchingMethod (getterName m)
        else if isTupleTy t || isDictTy t || t.vector?.isSome then .typeMismatch .int .unknown else .notAList t)
  else pure ()

end MojoGrimoire.Check
