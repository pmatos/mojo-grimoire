import MojoGrimoire.Soundness.RunMain
import MojoGrimoire.Soundness.ScalarBlockCheck
import MojoGrimoire.Soundness.ScalarCleanup
import MojoGrimoire.Soundness.ScalarEntry
import MojoGrimoire.Soundness.Source

/-!
Soundness for the first source fragment. All accepted scalar mains run on
the actual elaborator and interpreter at every fuel and available stack
depth. The flow checker supplies the frame of the body and its final
locals to the interpreter's function-exit cleanup.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

/-- The entire scalar fragment is sound for every interpreter fuel and stack depth. -/
theorem runScalarMain (p : SourceProgram) (fragment : ScalarMain p.core)
    (accepted : checkProgram p.core = .ok ()) (fuel depth : Nat) :
    Allowed (runMain (elaborateSource p).core fuel depth) := by
  change Allowed (runMain (elabProgram p.core) fuel depth)
  rw [elabProgram_scalar_source p fragment]
  obtain ⟨structs, body, funs, scalar⟩ := fragment
  have sources := (Bool.and_eq_true_iff.mp p.source).1
  simp only [funs, List.all_cons, List.all_nil, Bool.and_true] at sources
  have sourceBody := (Bool.and_eq_true_iff.mp sources).2
  obtain ⟨after, flow⟩ := accepted_main_blocks body structs funs accepted .flow (.inr rfl)
  have checked := checkedBlockRun body (s := mainStart .flow) rfl rfl ScalarVars.nil scalar sourceBody flow
  apply runMain_of_block funs (post := ScopePost [] after.vars []) _ _ fuel depth
  · intro n
    exact checked.run n false [] ⟨#[], #[], 0⟩ ScalarFrame.nil
  · intro n env machine retained
    exact destroyOwnedScalar retained.frame p.core n

/-- The first-fragment instance of the whole-language source soundness statement. -/
theorem soundScalarMain : SoundOnSource ScalarMain :=
  fun p fragment accepted fuel => runScalarMain p fragment accepted fuel _

end MojoGrimoire.Soundness
