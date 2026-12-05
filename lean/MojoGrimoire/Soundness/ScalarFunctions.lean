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
locals to the interpreter's function-exit cleanup, and a `return` cleans
up the locals itself. The type phase's missing-return rule makes a body
that reaches its end belong to a function returning `None`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

/-- The body of every function of an accepted program of scalar functions,
run from no variables, is safe at a fuel when every function is safe with
less fuel. It gives back a value of the function's result type and keeps
every cell of its caller. A body that reaches its end returns nothing,
which the missing-return rule allows only in a function returning `None`. -/
theorem scalarBodyRuns (p : SourceProgram) (fragment : ScalarFunctions p.core)
    (accepted : checkProgram p.core = .ok ()) {fd : FunDecl} (mem : fd ∈ p.core.funs)
    (fuel : Nat) (m : Machine) (calls : SafeCalls p.core fuel) :
    Executes (runBody p.core fuel fd.origin.isSome [] fd.body) m
      (fun r store => Returns fd.result r ∧ Extends m.store store) := by
  obtain ⟨params, origin, body⟩ := scalarFun_parts (fragment.2 fd mem)
  obtain ⟨after, flow⟩ := accepted_fun_block accepted mem
  obtain ⟨typeAfter, typeFlow, noMissing⟩ := accepted_fun_ends accepted mem
  have source := sourceBlock_of_fun p mem
  have checked := checkedBlockRun fd.body fragment origin params (s := funStart fd .flow)
    ⟨.inl rfl, rfl⟩ (funStart_vars_nil params .flow ▸ ScalarVars.nil) body source flow
  have typeChecked := checkedBlockRun fd.body fragment origin params (s := funStart fd .type)
    ⟨.inr rfl, rfl⟩ (funStart_vars_nil params .type ▸ ScalarVars.nil) body source typeFlow
  have noneResult : after.live = true → fd.result = .noneType := fun live => by
    rw [checked.live] at live
    exact noMissing (typeChecked.live.trans live)
  have empty := funStart_vars_nil params .flow
  have block : ∀ n, fuel = n + 1 → Executes (execBlock p.core n false [] fd.body) m
      (fun env store => after.live = true ∧ ScopePost [] after.vars [] m.store env store)
      (ReturnPost fd.result [] m.store) := by
    intro n eq
    have run := checked.run ⟨rfl, rfl⟩ n [] m (calls.mono (by omega)) (empty ▸ ScalarFrame.nil)
    rwa [empty] at run
  have runs := runBody_of_block (done := fun store => fd.result = .noneType ∧ Extends m.store store)
    fuel block fun n env s _ ⟨live, done⟩ =>
      (destroyOwnedScalar done.frame p.core n).weaken fun _ store cleaned =>
        ⟨noneResult live, (done.confined.trans cleaned).extends_nil⟩
  simp only [origin, Option.isSome_none]
  refine runs.weaken fun r store result => ?_
  rcases result with ⟨rfl, none, ext⟩ | ⟨returns, confined⟩
  · exact ⟨⟨.none, rfl, .inl ⟨rfl, none⟩⟩, ext⟩
  · exact ⟨returns, confined.extends_nil⟩

/-- Every function of an accepted program of scalar functions is safe to
call at every fuel. -/
theorem scalarSafeCalls (p : SourceProgram) (fragment : ScalarFunctions p.core)
    (accepted : checkProgram p.core = .ok ()) (fuel : Nat) : SafeCalls p.core fuel := by
  induction fuel with
  | zero => intro _ _ n lt; omega
  | succ k ih =>
    intro fd mem n lt m
    exact scalarBodyRuns p fragment accepted mem n m (ih.mono (Nat.lt_succ_iff.mp lt))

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
