import MojoGrimoireProofs.Soundness.RunMain
import MojoGrimoireProofs.Soundness.ScalarScope
import MojoGrimoireProofs.Soundness.ScalarCleanup

/-!
The shared exit of an ordinary function. Falling through cleans up
owned locals, leaving all borrows intact. Cleanup never writes a
struct, even when the block may have written through a mutable path.
A `return` cleans up on its way out of the block.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Run a block with its exit cleanup. A normal exit can only return
`None`. Both exits respect the same mutable paths and leave complete
values at the borrowed parts of cells. -/
theorem runScopedBody {prog : Program} {res : Ty} {body : List Stmt} {m : Machine} {env : Env}
    {before after : List VarState} {parts live : Bool} {fields : List Ref} (fuel : Nat)
    (block : ∀ n, fuel = n + 1 → Executes (execBlock prog n false (frameMark :: env) body) m
      (fun result store => live = true ∧
        ScopePostAt parts fields prog before after (frameMark :: env) m.store result store)
      (ReturnPostAt fields prog res (frameMark :: env) m.store))
    (noneResult : live = true → res = .noneType) :
    Executes (runBody prog fuel false env body) m (ReturnPostAt fields prog res env m.store) := by
  have runs := runBody_of_block (done := fun store => res = .noneType ∧
      ConfinedTo fields env env m.store store ∧ CleanupBindings prog store env ∧ Owners env)
    fuel block fun n env' s _ ⟨live, done⟩ =>
      (destroyOwnedScalar done.frame n).weaken fun _ store ⟨cleanup, cleaned⟩ => by
        obtain ⟨new, eq, -⟩ := done.locals
        have around : CleanupBindings prog store (frameMark :: env) := (eq ▸ cleanup).suffix
        have owners : Owners (frameMark :: env) := (eq ▸ done.frame.owners).suffix
        exact ⟨noneResult live, (done.confined.trans (cleaned.allow fields)).scope.unmark, around, owners⟩
  refine runs.weaken fun r store result => ?_
  rcases result with ⟨rfl, none, confined, cleanup⟩ | ⟨returns, confined, cleanup⟩
  · exact ⟨⟨.none, rfl, .inl ⟨rfl, none⟩⟩, confined, cleanup⟩
  · exact ⟨returns, confined.unmark, cleanup⟩

end MojoGrimoire.Soundness
