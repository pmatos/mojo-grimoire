import MojoGrimoire.Soundness.ScalarLocals

/-!
Scalar print arguments are prepared before their values are loaded. A print
of checked scalar arguments either exhausts its budget or succeeds, and a
successful print preserves the store and the local environment.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Preparing a list of independent read-only arguments preserves the
machine and supplies one result satisfying the postcondition per argument. -/
theorem Gives.mapList {α β : Type} {m : Machine} (f : α → EvalM β) (xs : List α)
    (q : β → Prop) (each : ∀ a ∈ xs, Gives (f a) m q) :
    Gives (xs.mapM f) m (fun ys => ∀ y ∈ ys, q y) := by
  induction xs with
  | nil => exact Gives.pure m (by simp)
  | cons x xs ih =>
    obtain ⟨a, qa, read⟩ := each x (.head _)
    obtain ⟨bs, all, rest⟩ := ih (fun b mem => each b (.tail _ mem))
    refine ⟨a :: bs, fun v mem => ?_, ?_⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact qa
      · exact all v mem
    · simp only [List.mapM_cons]
      exact read.bind (rest.bind (ReadOnly.pure _ _))

/-- The actual print operation evaluates and then loads every scalar argument
without changing the local store. -/
theorem printScalar {vars env m} (frame : ScalarFrame m.store vars env) (prog : Program)
    (args : List Expr) (typed : ∀ e ∈ args, ∃ t, ScalarTyped vars e t) (fuel : Nat) :
    Executes (printLine (evalOperand prog fuel env) (loadOperand prog fuel env) args)
      m (fun _ store => store = m.store) := by
  let prep : Expr → EvalM (Sum String Operand) := fun
    | .str text => pure (.inl text)
    | e => do pure (.inr (← evalOperand prog fuel env e))
  let good : Sum String Operand → Prop := fun part => ∃ t o, part = .inr o ∧ OperandAt m t o
  have prepAll (e) (mem : e ∈ args) : Gives (prep e) m good := by
    obtain ⟨t, deriv⟩ := typed e mem
    obtain ⟨o, ho, run⟩ := (frame.eval prog deriv).operand fuel
    refine ⟨.inr o, ⟨t, o, rfl, ho⟩, ?_⟩
    have wrap : ReadOnly (do pure (Sum.inr (α := String) (← evalOperand prog fuel env e))) m (.inr o) :=
      run.bind (ReadOnly.pure _ _)
    cases deriv <;> exact wrap
  obtain ⟨os, ok, prepared⟩ := Gives.mapList prep args good prepAll
  let rank := fun | Sum.inr (o : Operand) => o.rank | Sum.inl (_ : String) => 2
  have ordinary : os.all (rank · == 2) = true := by
    apply List.all_eq_true.mpr
    intro part mem
    obtain ⟨t, o, rfl, ho⟩ := ok part mem
    simp [rank, ho.rank]
  let load : Sum String Operand → EvalM String := fun
    | .inl text => pure text
    | .inr o => do pure (← loadOperand prog fuel env o).show
  have loadAll (part) (mem : part ∈ os) : Gives (load part) m (fun _ => True) := by
    obtain ⟨t, o, rfl, ho⟩ := ok part mem
    obtain ⟨v, _, run⟩ := ho.load prog fuel env
    exact ⟨v.show, True.intro, run.bind (ReadOnly.pure _ _)⟩
  obtain ⟨parts, _, rendered⟩ := Gives.mapList load os (fun _ => True) loadAll
  have loaded : ReadOnly (loadFirst rank load os) m parts := by
    simpa only [loadFirst, ordinary, ite_true, bind_pure] using rendered
  exact prepared.bindExec (loaded.bindExec (show Executes (emit (" ".intercalate parts)) m _ from
    fun _ => ⟨rfl, rfl⟩))

/-- A scalar print statement keeps the local environment and its store cells. -/
theorem execScalarPrint {vars env m} (frame : ScalarFrame m.store vars env) (prog : Program)
    (args : List Expr) (typed : ∀ e ∈ args, ∃ t, ScalarTyped vars e t) (refs : Bool) (fuel : Nat) :
    Executes (execStmt prog fuel refs env (.print args)) m (fun env' store =>
      env' = env ∧ ScalarFrame store vars env' ∧ Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    apply Executes.nested 1
    apply (printScalar frame prog args typed n).bind
    intro _ state same
    exact Executes.pure ⟨rfl, same ▸ frame, same ▸ Confined.refl env m.store⟩

end MojoGrimoire.Soundness
