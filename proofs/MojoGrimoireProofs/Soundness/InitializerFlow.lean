import MojoGrimoireProofs.Check.EndBranches
import MojoGrimoireProofs.Soundness.InitializerRun

/-!
The exit of each initializer block determines which field paths may still
be blank. The same records determine whether the receiver may be
replaced. The second pass through a loop matters when its first pass
makes the receiver unsafe to replace.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Each outgoing marker was covered at entry. -/
def PendingWithin (before after : List Path) : Prop :=
  ∀ p ∈ after, ∃ q ∈ before, q <+: p

variable {prog : Program} {fd : FunDecl} {name : Name} {ps : List Param} {fresh : Bool}
  {before after target : List Path} {s last : Check.State} {v : VarState}
  {c : Expr} {yes no body tail : List Stmt}

theorem PendingWithin.trans (first : PendingWithin before after) (next : PendingWithin after target) :
    PendingWithin before target := by
  intro p mem
  obtain ⟨q, hq, sub⟩ := next p mem
  obtain ⟨r, hr, up⟩ := first q hq
  exact ⟨r, hr, up.trans sub⟩

theorem PendingWithin.ready (within : PendingWithin before after) {t : Ty} {w : Value}
    (ready : ReceiverPathReady prog t after w) : ReceiverPathReady prog t before w := by
  refine ⟨ready.typed, ?_⟩
  intro q u path blank
  obtain ⟨p, mem, sub⟩ := ready.covered path blank
  obtain ⟨r, hr, up⟩ := within p mem
  exact ⟨r, hr, up.trans sub⟩

end MojoGrimoire.Soundness
