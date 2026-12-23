import MojoGrimoireProofs.Check.ElaborationReceiverExit
import MojoGrimoireProofs.Check.ElaborationInitReceiver
import MojoGrimoireProofs.Check.ElaborationDeinitEntry
import MojoGrimoireProofs.Check.ElaborationPassBody
import MojoGrimoireProofs.Check.ElaborationDecl
import MojoGrimoireProofs.Check.EnvCases
import MojoGrimoireProofs.Check.ElaborationSwapBase

/-!
The checks of an initializer's or a destructor's body after its block: it
returns nothing, so no return is ever missing, and where its end is
reachable the tests of a return apply to every binding. Given what the
statement simulation of the remaining parts of #38 gives for the block
(`ReceiverBlocks`), the type and flow results of these bodies carry over to
the elaborated program. For an initializer the record of `self` is the
same in both programs, and its tests carry over. For a destructor the
results take any relation between the two receivers that carries those
tests over; one that holds whenever `self` stays in place is that the
elaborated `self` ends destroyed field by field.
-/

namespace MojoGrimoire.Check.ReceiverPreservation

open MojoGrimoire.Core MojoGrimoire.Elab PassBodyPreservation ValidationPreservation

/-- What a body runs after its signature and origin are checked. -/
def bodyRun (p : Program) (fd : FunDecl) : CheckM (Option CheckError) := do
  checkBlock p fd fd.body
  if let some k := exitOutside fd.body then return some (CheckError.notInLoop k.keyword)
  if !(← get).live then return none
  if fd.result != Ty.noneType || fd.origin.isSome then return some (CheckError.missingReturn fd.name)
  checkExit p
  return none

/-- The receiver-agnostic frame that the statement simulation gives: a
binding whose name roots no slot in `owned` keeps its record. -/
def KeepsUnowned (owned : List Place) (v v' : VarState) : Prop :=
  (∀ q ∈ owned, (splitPlace q).1 ≠ v.name) → v' = v

/-- The slots that the elaborated initializer `fd` owns. -/
def initOwned (p : Program) (fd : FunDecl) : List Place :=
  union (ownedParams fd.params).reverse (declaredBlock (tempBlock p (paramEnv fd.params) 0 fd.body).1).reverse

/-- A receiver relation for destructors: the elaborated receiver ends
destroyed field by field. It holds for every destructor that keeps `self`
in place, but not for one that moves `self` out whole, so the destructor
results take any relation that carries the tests of a return over. -/
def FieldwiseEnd (_v w : VarState) : Prop := ∃ ds, Fieldwise w ds

end MojoGrimoire.Check.ReceiverPreservation
