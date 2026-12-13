import MojoGrimoireProofs.Soundness.RunMain
import MojoGrimoireProofs.Soundness.ScalarScope
import MojoGrimoireProofs.Soundness.ScalarCleanup

/-!
The shared exit of an ordinary function. Falling through cleans up
owned locals, leaving all borrows intact. Cleanup never writes a
struct, even when the block may have written through a mutable path.
An explicit return has already dealt with its locals.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- If no struct changed, every list of allowed paths suffices. -/
theorem Confined.allow {env result old new} (h : Confined env result old new) (fields : List Ref) :
    ConfinedTo fields env result old new := by
  refine ⟨h.size, h.outside, fun slot => ?_, h.fresh⟩
  exact .same slot ((h.structs slot).unchanged (by simp))

/-- Run a block with its exit cleanup. A normal exit can only return
`None`. Both exits respect the same mutable paths and leave complete
values at the borrowed parts of cells. -/
theorem runScopedBody {prog : Program} {res : Ty} {body : List Stmt} {m : Machine} {env : Env}
    {before after : List VarState} {parts live : Bool} {fields : List Ref} (fuel : Nat)
    (block : ∀ n, fuel = n + 1 → Executes (execBlock prog n false env body) m
      (fun result store => live = true ∧ ScopePostAt parts fields prog before after env m.store result store)
      (ReturnPostAt fields prog res env m.store))
    (noneResult : live = true → res = .noneType) :
    Executes (runBody prog fuel false env body) m (ReturnPostAt fields prog res env m.store) := by
  have runs := runBody_of_block (done := fun store => res = .noneType ∧
      ConfinedTo fields env env m.store store ∧ Borrowed prog env store)
    fuel block fun n env' s _ ⟨live, done⟩ =>
      (destroyOwnedScalar done.frame n).weaken fun _ store ⟨cleanup, cleaned⟩ => by
        obtain ⟨new, eq, -⟩ := done.locals
        exact ⟨noneResult live, (done.confined.trans (cleaned.allow fields)).scope, (eq ▸ cleanup.borrowed).suffix⟩
  refine runs.weaken fun r store result => ?_
  rcases result with ⟨rfl, none, confined, borrowed⟩ | ret
  · exact ⟨⟨.none, rfl, .inl ⟨rfl, none⟩⟩, confined, borrowed⟩
  · exact ret

end MojoGrimoire.Soundness
