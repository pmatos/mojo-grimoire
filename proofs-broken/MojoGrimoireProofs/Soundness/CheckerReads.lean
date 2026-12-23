import MojoGrimoireProofs.Check.ArgOrderFacts

/-! Successful scalar checks inspect the current frame. The type checker
may reject an expression at an earlier diagnostic, but a successful
read-only check carries both its result and the original frame. A check
may record the places that a call changes, which later operands of the
same statement are checked against, and nothing else; whatever changes it
starts with are recorded, it behaves the same. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace CheckReads

theorem copyLast {α : Type} {x : CheckM α} {s} {P} (h : CheckReads x s P) :
    CheckReads (Check.copyLast x) s P :=
  catchAll h fun err => (copyLastRetry x err s).weaken fun _ f => f.elim

end CheckReads

namespace CheckDoes

/-- A check that copies last satisfies what the check gives: the retry
after an implicit copy never succeeds. -/
theorem copyLast {α : Type} {x : CheckM α} {s} {Q} (h : CheckDoes x s Q) :
    CheckDoes (Check.copyLast x) s Q :=
  catchAll h fun err => never (CheckReads.copyLastRetry x err s)

end CheckDoes

end MojoGrimoire.Soundness
