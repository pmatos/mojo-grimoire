import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Soundness.InitializerCall
import MojoGrimoireProofs.Soundness.CheckFunctions
import MojoGrimoireProofs.Soundness.ScalarFrame
import MojoGrimoireProofs.Soundness.StructArgs
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarCleanup
import MojoGrimoireProofs.Check.RefWrites

/-!
The parameters of an initializer stay separate from the receiver.
Each write replaces the receiver's record at the end of the validation
frame, and changes just its cell at the head of the runtime environment.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The runtime binding for the non-owned receiver. -/
def receiverEnv (name : Name) (loc : Nat) (rest : Env) : Env :=
  ("self", ⟨⟨loc, []⟩, false, .struct name, false⟩) :: rest

variable {prog : Program} {name : Name} {ps : List Param} {s : Check.State} {v : VarState}
  {rest : Env} {loc : Nat} {m : Machine}

/-- Cleaning the initializer frame skips the receiver itself. -/
theorem destroyOwned_receiver (prog : Program) (fuel : Nat) (name : Name) (loc : Nat) (rest : Env) :
    destroyOwned prog fuel (receiverEnv name loc rest) = destroyOwned prog fuel rest := by
  cases fuel <;> simp [destroyOwned, receiverEnv, List.forM_append]

/-- The receiver cell cannot be one of the scalar cells changed by
expression evaluation, including when it holds the blank of an empty
struct. -/
theorem ReceiverPathReady.notScalar {pending : List Path} {w : Value}
    (ready : ReceiverPathReady prog (.struct name) pending w) (t : Ty) : ¬ ScalarValue t w := by
  cases ready.typed with
  | scalar value => cases value
  | _ => intro scalar; cases scalar

/-- Only ordinary parameter cells can change while evaluating an
expression in an initializer. -/
theorem Overwrites.withoutReceiver {old new : Array Value} {w : Value} {pending : List Path}
    (h : Overwrites (receiverEnv name loc rest) old new) (slot : old[loc]? = some w)
    (ready : ReceiverPathReady prog (.struct name) pending w) : Overwrites rest old new := by
  refine ⟨h.size, fun i lt => ?_⟩
  rcases h.cells i lt with same | ⟨⟨b, mem, eq⟩, t, before, after, prev, now, was, isNow⟩
  · exact .inl same
  rcases List.mem_cons.mp mem with rfl | mem
  · change loc = i at eq
    subst i
    cases prev.symm.trans slot
    exact absurd was (ready.notScalar t)
  exact .inr ⟨⟨b, mem, eq⟩, .inl ⟨t, before, after, prev, now, was, isNow⟩⟩

end MojoGrimoire.Soundness
