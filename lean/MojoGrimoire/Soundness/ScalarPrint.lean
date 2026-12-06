import MojoGrimoire.Soundness.ScalarLocals

/-!
Scalar print arguments are all evaluated, from left to right, before
their values are loaded. A print of checked scalar arguments either
exhausts its budget or succeeds, and a successful print keeps the local
environment and overwrites the store for its variables: a call among its
arguments may add cells and overwrite the scalars of variables passed
`mut`.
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

/-- Running each element of a list in turn, where each step overwrites
the store for the variables `env`, gives one result per element that
holds in the final store, provided the results stay true as the store is
overwritten. -/
theorem Executes.mapList {α β : Type} {m : Machine} {env : Env} (f : α → EvalM β) (xs : List α)
    (q : Array Value → β → Prop) (grow : ∀ s s' b, q s b → Overwrites env s s' → q s' b)
    (each : ∀ a ∈ xs, ∀ s : Machine, Overwrites env m.store s.store →
      Executes (f a) s (fun b store => q store b ∧ Overwrites env s.store store)) :
    Executes (xs.mapM f) m (fun ys store => (∀ y ∈ ys, q store y) ∧ Overwrites env m.store store) := by
  induction xs generalizing m with
  | nil => exact Executes.pure ⟨by simp, Overwrites.refl _ _⟩
  | cons x xs ih =>
    simp only [List.mapM_cons]
    apply (each x (.head _) m (Overwrites.refl _ _)).bind
    rintro b s ⟨qb, first⟩
    apply (ih (m := s) fun a mem s' more => each a (.tail _ mem) s' (first.trans more)).bind
    rintro bs s' ⟨all, rest⟩
    refine Executes.pure ⟨fun y mem => ?_, first.trans rest⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact grow _ _ _ qb rest
    · exact all y mem

/-- The actual print operation evaluates every scalar argument, from left
to right, and then loads them. Evaluating an argument may call a
function, which overwrites the store for the variables; nothing else
changes it. -/
theorem printScalar {prog vars env m fuel} (frame : ScalarFrame m.store vars env)
    (calls : SafeCalls prog fuel) (args : List Expr)
    (typed : ∀ e ∈ args, ∃ t, ScalarTyped prog vars e t) :
    Executes (printLine (evalOperand prog fuel env) (loadOperand prog fuel env) args)
      m (fun _ store => Overwrites env m.store store) := by
  let prep : Expr → EvalM (Sum String Operand) := fun
    | .str text => pure (.inl text)
    | e => do pure (.inr (← evalOperand prog fuel env e))
  let good : Array Value → Sum String Operand → Prop := fun store part =>
    ∃ t o, part = .inr o ∧ OperandAt store t o
  have prepAll (e) (mem : e ∈ args) (s : Machine) (grown : Overwrites env m.store s.store) :
      Executes (prep e) s (fun part store => good store part ∧ Overwrites env s.store store) := by
    obtain ⟨t, deriv⟩ := typed e mem
    have run := (evalScalarTyped deriv fuel s calls (frame.overwrite grown)).operand
    have wrap : Executes (do pure (Sum.inr (α := String) (← evalOperand prog fuel env e))) s
        (fun part store => good store part ∧ Overwrites env s.store store) :=
      run.bind fun o _ ⟨ho, more⟩ => Executes.pure ⟨⟨t, o, rfl, ho⟩, more⟩
    cases deriv <;> exact wrap
  have grow : ∀ s s' part, good s part → Overwrites env s s' → good s' part :=
    fun _ _ _ ⟨t, o, eq, ho⟩ more => ⟨t, o, eq, ho.overwrite more⟩
  apply (Executes.mapList prep args good grow prepAll).bind
  rintro os s ⟨ok, grown⟩
  let rank := fun | Sum.inr (o : Operand) => o.rank | Sum.inl (_ : String) => 2
  have ordinary : os.all (rank · == 2) = true := by
    apply List.all_eq_true.mpr
    intro part mem
    obtain ⟨t, o, rfl, ho⟩ := ok part mem
    simp [rank, ho.rank]
  let load : Sum String Operand → EvalM String := fun
    | .inl text => pure text
    | .inr o => do pure (← loadOperand prog fuel env o).show
  have loadAll (part) (mem : part ∈ os) : Gives (load part) s (fun _ => True) := by
    obtain ⟨t, o, rfl, ho⟩ := ok part mem
    obtain ⟨v, _, run⟩ := ho.load prog fuel env
    exact ⟨v.show, True.intro, run.bind (ReadOnly.pure _ _)⟩
  obtain ⟨parts, _, rendered⟩ := Gives.mapList load os (fun _ => True) loadAll
  have loaded : ReadOnly (loadFirst rank load os) s parts := by
    simpa only [loadFirst, ordinary, ite_true, bind_pure] using rendered
  exact loaded.bindExec (show Executes (emit (" ".intercalate parts)) s _ from
    fun _ => ⟨rfl, grown⟩)

/-- A scalar print statement keeps the local environment, and overwrites
the store for its variables by calling functions. -/
theorem execScalarPrint {prog vars env m fuel} (frame : ScalarFrame m.store vars env)
    (args : List Expr) (typed : ∀ e ∈ args, ∃ t, ScalarTyped prog vars e t) (refs : Bool)
    (calls : SafeCalls prog fuel) :
    Executes (execStmt prog fuel refs env (.print args)) m (fun env' store =>
      env' = env ∧ ScalarFrame store vars env' ∧ Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    apply Executes.nested 1
    apply (printScalar frame (calls.mono (Nat.le_succ n)) args typed).bind
    intro _ state grown
    exact Executes.pure ⟨rfl, frame.overwrite grown, Confined.ofOverwrites grown⟩

end MojoGrimoire.Soundness
