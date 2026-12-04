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
depth. A body may call any of the functions, itself included. The body of
every function is safe at some fuel when every function is safe at less
fuel, and induction on fuel makes every function safe at every fuel. The
flow check of a function supplies the frame of its body and its final
locals to the interpreter's function-exit cleanup.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

/-- The body of every function of an accepted program of scalar functions,
run from no variables, is safe at a fuel when every function is safe with
less fuel. It gives back nothing and keeps every cell of its caller. -/
theorem scalarBodyRuns (p : SourceProgram) (fragment : ScalarFunctions p.core)
    (accepted : checkProgram p.core = .ok ()) {fd : FunDecl} (mem : fd ∈ p.core.funs)
    (fuel : Nat) (m : Machine) (calls : SafeCalls p.core fuel) :
    Executes (runBody p.core fuel fd.origin.isSome [] fd.body) m
      (fun r store => r = .value .none ∧ Extends m.store store) := by
  obtain ⟨params, body⟩ := scalarFun_parts (fragment.2 fd mem)
  obtain ⟨after, flow⟩ := accepted_fun_block accepted mem
  have empty := funStart_vars_nil params .flow
  have checked := checkedBlockRun fd.body fragment rfl rfl (empty ▸ ScalarVars.nil) body
    (sourceBlock_of_fun p mem) flow
  apply runBody_of_block (post := ScopePost [] after.vars [] m.store) fuel
  · intro n eq
    have run := checked.run n fd.origin.isSome [] m (calls.mono (by omega)) (empty ▸ ScalarFrame.nil)
    rwa [empty] at run
  · intro n env s _ done
    apply (destroyOwnedScalar done.frame p.core n).weaken
    intro _ store cleaned
    exact (done.confined.trans cleaned).extends_nil

/-- Every function of an accepted program of scalar functions is safe to
call at every fuel. -/
theorem scalarSafeCalls (p : SourceProgram) (fragment : ScalarFunctions p.core)
    (accepted : checkProgram p.core = .ok ()) (fuel : Nat) : SafeCalls p.core fuel := by
  induction fuel with
  | zero => intro _ _ n lt; omega
  | succ k ih =>
    intro fd mem n lt m
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact ih fd mem n lt m
    · exact scalarBodyRuns p fragment accepted mem n m ih

/-- Every program of scalar functions is sound for every interpreter fuel
and stack depth. -/
theorem runScalarFunctions (p : SourceProgram) (fragment : ScalarFunctions p.core)
    (accepted : checkProgram p.core = .ok ()) (fuel depth : Nat) :
    Allowed (runMain (elaborateSource p).core fuel depth) := by
  change Allowed (runMain (elabProgram p.core) fuel depth)
  rw [elabProgram_scalar_source p fragment]
  obtain ⟨fd, found, mem⟩ := accepted_main accepted
  exact runMain_of_body found (scalarFun_parts (fragment.2 fd mem)).1 (returned := fun _ _ => True)
    (fun n m _ => (scalarBodyRuns p fragment accepted mem n m
      (scalarSafeCalls p fragment accepted n)).weaken fun _ _ _ => True.intro) fuel depth

/-- The fragment of scalar functions is an instance of the whole-language
source soundness statement. -/
theorem soundScalarFunctions : SoundOnSource ScalarFunctions :=
  fun p fragment accepted fuel => runScalarFunctions p fragment accepted fuel _

end MojoGrimoire.Soundness
