import MojoGrimoire.Soundness.CheckFunctions
import MojoGrimoire.Soundness.RunMain
import MojoGrimoire.Soundness.ScalarBlockCheck
import MojoGrimoire.Soundness.ScalarCleanup
import MojoGrimoire.Soundness.ScalarEntry
import MojoGrimoire.Soundness.Source

/-!
Soundness for programs of scalar functions. Each accepted program runs
its `main`, found among any number of parameterless scalar functions, on
the actual elaborator and interpreter at every fuel and available stack
depth. The flow check of `main` supplies the frame of its body and its
final locals to the interpreter's function-exit cleanup. The scalar
grammar has no calls yet, so the other functions are checked but never
run.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

/-- Every program of scalar functions is sound for every interpreter fuel
and stack depth. -/
theorem runScalarFunctions (p : SourceProgram) (fragment : ScalarFunctions p.core)
    (accepted : checkProgram p.core = .ok ()) (fuel depth : Nat) :
    Allowed (runMain (elaborateSource p).core fuel depth) := by
  change Allowed (runMain (elabProgram p.core) fuel depth)
  rw [elabProgram_scalar_source p fragment]
  obtain ⟨fd, found, mem⟩ := accepted_main accepted
  obtain ⟨params, body⟩ := scalarFun_parts (fragment.2 fd mem)
  obtain ⟨after, flow⟩ := accepted_fun_block accepted mem
  have empty := funStart_vars_nil params .flow
  have checked := checkedBlockRun fd.body rfl rfl (empty ▸ ScalarVars.nil) body
    (sourceBlock_of_fun p mem) flow
  apply runMain_of_block found params (post := ScopePost [] after.vars []) _ _ fuel depth
  · intro n
    have run := checked.run n fd.origin.isSome [] ⟨#[], #[], 0⟩ (empty ▸ ScalarFrame.nil)
    rwa [empty] at run
  · intro n env machine retained
    exact destroyOwnedScalar retained.frame p.core n

/-- The fragment of scalar functions is an instance of the whole-language
source soundness statement. -/
theorem soundScalarFunctions : SoundOnSource ScalarFunctions :=
  fun p fragment accepted fuel => runScalarFunctions p fragment accepted fuel _

end MojoGrimoire.Soundness
