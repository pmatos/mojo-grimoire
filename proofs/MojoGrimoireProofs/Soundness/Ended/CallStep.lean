import MojoGrimoireProofs.Soundness.Ended.MethodStep
import MojoGrimoireProofs.Soundness.Ended.Printing

/-!
A call in both runs, given what holds of the body of its function.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog]

/-- What the call of a function does in both runs with the fuel `n` of the explicit one: what `fin` and
`fin'` do after its body, from states that differ from the first ones only in the `mut` arguments. -/
def FunOk (q : Program) (n : Nat) : Prop := ∀ {env : Env} {h : Held} {fd : FunDecl} {ms : List Name}
  {as : List Arg} {s S : St} {t T : Thunk (List Name)} {fin : Result → List Arg → EvalM Unit} {fin' : Nat → Result → List Arg → EvalM Unit}
  {raised : List Arg → EvalM Unit} {raised' : Nat → List Arg → EvalM Unit}
  {Q : Post Result Result} {k : Nat}, function q fd = true → Given q s.store S.store env k fd.params ms as → (∀ x ∈ ms, h.full x = some true) → ms.Nodup →
  Good s S → Scope s.store S.store h env →
  (∀ w s' S', Flat w → Good s' S' → Moves h h env s.store S.store s'.store S'.store →
    Sim t T (fin (.value w) as) (fun N => fin' N (.value w) as) s' S' fun _ _ s'' S'' => Q (.value w.narrow) (.value w.narrow) s'' S'') →
  Sim t T (callFun q n fd as fin raised) (fun N => callFun (stripProgram q) N (stripFun fd) as (fin' N) (raised' N)) s S Q

omit [NoCopies q] in
theorem backs_none {ps : List Param} : ∀ {args : List Expr} {h h' : Held} {ls : List (Bool × Option Late)} {ms : List Name}
    (_ : arguments q h ps args = some (h', ls, ms)) (prog : Program) (env : Env),
    backsIn prog env ps args = false ∧ backsIn prog env ps (stripExprs args) = false := by
  induction ps with
  | nil => intro args h h' ls ms _ prog env; exact ⟨by simp [backsIn], by simp [backsIn]⟩
  | cons prm ps ih =>
    intro args h h' ls ms k prog env
    cases args with
    | nil => exact ⟨by simp [backsIn], by simp [backsIn, stripExprs]⟩
    | cons a args =>
      rw [arguments.eq_def] at k
      simp only at k
      unfold backsIn at ih ⊢
      rw [stripExprs, List.zip_cons_cons, List.zip_cons_cons, List.any_cons, List.any_cons]
      by_cases conv : prm.conv = .mutable
      · simp only [conv, beq_self_eq_true, ite_true] at k
        by_cases is : ∃ x, a = .place (.var x)
        · obtain ⟨x, rfl⟩ := is
          simp only [Option.ite_none_left_eq_some, Option.map_eq_some_iff] at k
          obtain ⟨-, ⟨h₁, ls', ms'⟩, k, -⟩ := k
          rw [(ih k prog env).1, (ih k prog env).2, stripExpr, stripPlace]
          simp [Interp.lateCall, intElemAt]
        · split at k
          · exact absurd ⟨_, rfl⟩ is
          · cases k
      · have conv' : (prm.conv == .mutable) = false := by simpa using conv
        have rest : ∃ g r, arguments q g ps args = some r := by
          simp only [conv', Bool.false_eq_true, ite_false] at k
          split at k
          · split at k
            · cases k
            · obtain ⟨g, -, k⟩ := Option.bind_eq_some_iff.mp k
              obtain ⟨r, k, -⟩ := Option.bind_eq_some_iff.mp k
              exact ⟨g, r, k⟩
          · obtain ⟨g, -, k⟩ := Option.bind_eq_some_iff.mp k
            obtain ⟨r, k, -⟩ := Option.bind_eq_some_iff.mp k
            exact ⟨_, r, k⟩
        obtain ⟨_, _, k₂⟩ := rest
        rw [(ih k₂ prog env).1, (ih k₂ prog env).2]
        simp [conv']

omit [NoCopies q] in
theorem params_ins : ∀ {ps : List Param} {g : Held}, Ended.params q ps = some g → ∀ prm ∈ ps, prm.conv ≠ .out
  | [], _, _ => by simp
  | prm :: ps, g, k => by
    obtain ⟨c, g', -, one, k, -⟩ := params_cons k
    refine List.forall_mem_cons.mpr ⟨?_, params_ins k⟩
    rcases param_cases one with ⟨scalar, -⟩ | ⟨_, _, -, conv, -⟩
    · rcases (scalarParam_parts scalar).1 with c | c | c <;> rw [c] <;> decide
    · rw [conv]; decide

theorem callStep {n : Nat} (good : Ended.program q = true) (oks : ∀ m ≤ n, ExprOk q m ∧ ResultOk q m ∧ OperandOk q m ∧ MadeOk q m) (F :
    FunOk q n) : CallOk q (n + 1) := by
  intro env h h' e pre early post s S t T d D acc g sc
  unfold calls at acc
  split at acc
  rotate_left
  · rw [stripExpr, stripPlace]
    exact Sim.succ (Sim.succ (methodStep (fun m le => (oks m le).2.2.1) d D acc g sc))
  · cases acc
  rename_i f args
  rw [stripExpr]
  refine Sim.succ ?_
  have plain := call_method acc
  have temps := call_temps acc
  rw [call] at acc
  simp only [plain, temps, List.isEmpty_nil, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false] at acc
  cases k : findFun q f with
  | none =>
    rw [k] at acc
    simp only at acc
    split at acc
    · rename_i is
      have is : f = "len" := by simpa using is
      subst is
      exact lenStep plain k temps d D acc g sc
    split at acc
    · cases acc
    · rename_i is
      have is : f = "print" := by simpa using is
      subst is
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
      obtain ⟨⟨h₁, ls⟩, k₁, h₂, k₂, k₃⟩ := acc
      rw [drops_append, Option.bind_eq_some_iff] at k₃
      obtain ⟨h₃, k₃, k₄⟩ := k₃
      rw [drops_append] at k₄
      obtain ⟨h₄, k₄, k₅⟩ := Option.bind_eq_some_iff.mp k₄
      obtain ⟨hid, no, e⟩ := evalCall_print (env := env) plain (written_unmarked k₁).1 pre early post (.inl temps) k d n
      obtain ⟨hid', right⟩ := Classical.skolem.mp fun N => evalCall_print (env := env) (args := stripExprs args) (strip_plain plain) (written_unmarked k₁).2 [] [] [] (.inr rfl)
        (by rw [strip_findFun, k]; rfl) D N
      rw [e]
      simp only [fun N => (right N).2]
      refine Sim.level (Sim.bind (Sim.turn g) fun _ _ _ _ _ ⟨e, e'⟩ => ?_)
      subst e e'
      refine (writtenStep (oks n (Nat.le_refl _)).2.2.1 k₁ k₂ g sc _ _).bind fun r r' s' S' g ⟨e, f, f', m⟩ => ?_
      rw [e]
      simp only [destroyWritten_flat f, destroyWritten_flat f']
      refine Sim.bind (Q := fun _ _ s'' S'' => s''.store = s'.store ∧ S''.store = S'.store) (Sim.writeText g fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ s'' S'' g ⟨e, e'⟩ => ?_
      rw [← e, ← e'] at m
      simp only [pure_bind]
      refine Sim.bindLeft (ownDropAll m.scope k₃ n) fun _ st f₁ => ?_
      refine Sim.bindRight detDropNone ?_
      refine Sim.bind ((finishSim (s₀ := { s'' with store := st }) (S₀ := S'') (f₁.good g rfl rfl).size f₁.scope (f₁.good g rfl rfl) (.refl f₁.scope) k₄
        (w := .none) flat_none d D no (fun N => (right N).1) .nil .nil .nil)) fun _ _ s'' S'' g m' => ?_
      refine Sim.bindLeft (ownDropAll m'.scope k₅ n) fun _ st f₂ => ?_
      refine Sim.bindRight detDropNone ?_
      exact .pure (f₂.good g rfl rfl) ⟨.none, .none, .none, by cases d <;> rfl, by cases D <;> rfl, .same flat_none, .same flat_none, flat_none, (m.trans (f₁.moves.trans m')).trans f₂.moves⟩
  | some fd =>
    rw [k] at acc
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
    obtain ⟨⟨h₁, ls, ms⟩, k₁, h₂, k₂, h₃, k₃, h₄, k₄, acc⟩ := acc
    split at acc
    · cases acc
    · rename_i muts
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at muts
      have all : ∀ x ∈ ms, h₄.full x = some true := fun x hx => by simpa using List.any_eq_false.mp muts.1 x hx
      have nodup : ms.Nodup := by simpa using muts.2
      rw [drops_append] at acc
      obtain ⟨h₅, k₅, k₆⟩ := Option.bind_eq_some_iff.mp acc
      have mem := findFun_mem (by
        have := plain; simp only [plainCallee, Bool.and_eq_true] at this; simpa using this.1.1.2) k
      have fine : function q fd = true := by
        simp only [Ended.program, Bool.and_eq_true, List.all_eq_true] at good
        exact good.1.1.1.1 fd mem
      have parts := fine
      simp only [function, Bool.and_eq_true] at parts
      obtain ⟨⟨origin, _⟩, body⟩ := parts
      obtain ⟨g₀, params⟩ : ∃ g₀, Ended.params q fd.params = some g₀ := by
        cases e : Ended.params q fd.params with
        | none => rw [e] at body; cases body
        | some g₀ => exact ⟨g₀, rfl⟩
      have ins := params_ins params
      have origin : fd.origin = none := by simpa using origin
      obtain ⟨hid, raised, no, e⟩ := evalCall_fun (env := env) plain pre early post (.inl temps) k origin ins (backs_none k₁ q env).1 d n
      obtain ⟨hid', right⟩ := Classical.skolem.mp fun N => evalCall_fun (env := env) (prog := stripProgram q) (fd := stripFun fd) (args := stripExprs args)
        (strip_plain plain) [] [] [] (.inr rfl) (by rw [strip_findFun, k]; rfl) origin ins (backs_none k₁ (stripProgram q) env).2 D N
      obtain ⟨raised', right⟩ := Classical.skolem.mp right
      rw [e]
      simp only [fun N => (right N).2]
      refine Sim.level ?_
      have start := g
      refine ((argsStep (plain_method plain) args oks params k₁ g sc [] [])).bind fun qs Qs s' S' g ⟨qs', Qs', e, e', as, m⟩ => ?_
      simp only [List.reverse_nil, List.nil_append] at e e'
      subst e e'
      refine (simArgs g m.scope as k₂ k₃ n).bind fun vs Vs s₁ S₁ g₁ ⟨e, given, ⟨ys, Ys⟩, e', f₁⟩ => ?_
      subst e e'
      refine Sim.bindLeft (ownDropAll f₁.scope k₄ n) fun _ st f₂ => ?_
      refine Sim.bindRight detDropNone ?_
      have m' := m.trans (f₁.trans f₂).moves
      refine Sim.bind (Q := RessQ h h₅ env s S) ((F fine (given.grown f₂.grown .refl) all nodup (f₂.good g₁ rfl rfl) f₂.scope
        fun w s'' S'' f g m'' => ?_)) fun r r' s'' S'' g ⟨w, e, e', f, m''⟩ => ?_
      · refine (finishSim start.size sc g (m'.trans m'') k₅ f (d && !fd.raises.any) (D && !(stripFun fd).raises.any) no (fun N => (right N).1)
          (given.grown (f₂.grown.trans m''.grown) m''.grown') (ys.imp fun _ _ _ y => y.goes) (Ys.imp fun _ _ _ y => y.goes)).weaken
          fun _ _ s₁ S₁ _ m₁ => ?_
        exact ⟨w.narrow, rfl, rfl, f.narrow, m₁⟩
      · subst e e'
        refine Sim.bindLeft (ownDropAll m''.scope k₆ n) fun _ st f₃ => ?_
        refine Sim.bindRight detDropNone ?_
        exact .pure (f₃.good g rfl rfl) ⟨_, _, w, by cases d <;> cases fd.raises.any <;> rfl, by cases D <;> cases (stripFun fd).raises.any <;> rfl,
          .kept (b := !fd.raises.any) f, .kept (b := !(stripFun fd).raises.any) f, f, m''.trans f₃.moves⟩

end MojoGrimoire.Soundness.Ended
