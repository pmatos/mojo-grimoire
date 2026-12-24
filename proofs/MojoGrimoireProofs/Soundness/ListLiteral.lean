import MojoGrimoireProofs.Soundness.PlainValue
import MojoGrimoireProofs.Soundness.ScalarPrint

/-!
A list literal of scalar elements, `[e₁, …, eₙ]` of the type `List[u]`,
or `List[u]()` when it has none. Its elements are evaluated left to
right, each from the machine the one before it leaves, then read, and it
gives the list of the values read. An element may call a function, which
may overwrite the scalars of variables passed `mut`, so an element
located before the call is read with the value the call leaves.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- Leaving values to die later always runs to its end. -/
theorem deferTemps (vs : List Value) (m : Machine) : RunsAs (vs.forM defer) m fun _ _ => True := by
  induction vs generalizing m with
  | nil => exact RunsAs.pure trivial
  | cons v rest ih =>
    exact RunsAs.bind (q := fun _ _ => True) (fun _ writable => ⟨⟨rfl, writable⟩, trivial⟩) fun _ s _ => ih s

/-- Leaving the temporaries of operands to die later always runs to its
end. -/
theorem deferOperands (os : List Operand) (m : Machine) :
    RunsAs (os.forM fun o => (searchTemps o).forM defer) m fun _ _ => True := by
  induction os generalizing m with
  | nil => exact RunsAs.pure trivial
  | cons o rest ih =>
    exact (deferTemps _ m).bind fun _ s _ => ih s

end MojoGrimoire.Soundness
