import MojoGrimoireProofs.Check.ElaborationDropIndex

/-!
Failure transfer for the second-pass induction of #38. Some checks catch a
failure of a probe and go on: `rejectNoneCopy` treats a failed probe as a
type that is not `None`. Where the source probe fails, the probe of the
wrapping has to fail too, which `Follows` alone does not say. A check
`act'` tracks `act` (`Tracks`) when it follows it and fails whenever `act`
fails (`Fails`). The failure need not be the same error: a wrapping may
check an operand in another order, so its first error may differ.

A check of a place on its own (reading, transferring, subscripting,
typing it) is the same check at a wrapping of the place, whose erased form
is the same, so in two states of the same shape it succeeds in one exactly
when it succeeds in the other: its failure transfers by `Follows` the other
way round (`Fails.back`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- Whenever `act` fails from `s`, `act'` fails from `lowered`. -/
def Fails {α β : Type} (act : CheckM α) (act' : CheckM β) (s lowered : State) : Prop :=
  ∀ e, act.run s = .error e → ∃ e', act'.run lowered = .error e'

theorem catch_ok {α : Type} {x : CheckM α} {h : CheckError → CheckM α} {s : State} {v : α × State}
    (ok : x.run s = .ok v) : (tryCatch x h).run s = .ok v := by
  show tryCatch (x.run s) (fun e => (h e).run s) = _
  rw [ok]; rfl

end MojoGrimoire.Check.TypeCleanup
