import MojoGrimoireProofs.Soundness.Ended.Returns

/-!
`if` and `while` in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}
  {α β γ δ : Type}

/-! # Branches and loops -/

theorem Left.leave {x : After} {k K : Array Value} {e E : Env} (l : Left κ x env k K e E s S) (i : In κ env) (len :
    (env.filter (·.1 != "$frame")).length = h.length) :
    Left κ (leave h x) env k K env env s S := by
  obtain ⟨g, rfl, -, ⟨ext, rfl⟩, sc, -, f, le⟩ := l
  obtain ⟨h₁, h₂, rfl, sc'⟩ := sc.under
  refine ⟨h₂, ?_, rfl, ⟨[], rfl⟩, sc', i, f, le⟩
  have := sc'.length
  simp only [Ended.leave, Option.map_some, List.length_append]
  rw [show h₁.length + h₂.length - h.length = h₁.length by omega, List.drop_left]

theorem Left.joinLeft {a b r : After} {k K : Array Value} (l : Left κ a env k K env env s S) (j : joinAfter a b = some r) :
    Left κ r env k K env env s S := by
  obtain ⟨g, rfl, e, u, sc, i, f, le⟩ := l
  cases b with
  | none => cases j; exact ⟨g, rfl, e, u, sc, i, f, le⟩
  | some b =>
    simp only [joinAfter, Option.map_eq_some_iff] at j
    obtain ⟨m, j, rfl⟩ := j
    obtain ⟨rfl, names⟩ := joined_some j
    exact ⟨_, rfl, e, u, sc.join names, i, f, le⟩

theorem Left.joinRight {a b r : After} {k K : Array Value} (l : Left κ b env k K env env s S) (j : joinAfter a b = some r) :
    Left κ r env k K env env s S := by
  obtain ⟨g, rfl, e, u, sc, i, f, le⟩ := l
  cases a with
  | none => cases j; exact ⟨g, rfl, e, u, sc, i, f, le⟩
  | some a =>
    simp only [joinAfter, Option.map_eq_some_iff] at j
    obtain ⟨m, j, rfl⟩ := j
    obtain ⟨rfl, names⟩ := joined_some j
    exact ⟨_, rfl, e, u, join_comm names ▸ sc.join names.symm, i, f, le⟩

theorem Back.more {k K k' K' : Array Value} {r r' : Result} (b : Back κ k K r r' s S) (le : Both κ k' K' k K) : Back κ k' K' r r' s S :=
  ⟨le.trans b.1, b.2⟩

theorem Left.more {a : After} {k K k' K' : Array Value} {e E : Env} (b : Left κ a env k K e E s S) (le : Both κ k' K' k K) :
    Left κ a env k' K' e E s S := by
  obtain ⟨g, e, e', u, sc, i, f, le'⟩ := b
  exact ⟨g, e, e', u, sc, i, f, le.trans le'⟩

/-- The test of a branch or of a loop. -/
theorem testCond {n : Nat} (E : ExprOk q n) {e : Expr} (k : expr q h e = some h') (g : Good s S)
    (sc : Scope s.store S.store h env) :
    Sim t T (do asBool (← evalExpr q n env e)) (fun N => do asBool (← evalExpr (stripProgram q) N env (stripExpr e))) s S
      fun b b' s' S' => b' = b ∧ mayGive e b = true ∧ Moves h h' env s.store S.store s'.store S'.store := by
  have got : Gets (evalExpr q n env e false) fun v => ∀ w, literal e = some w → v = w := by
    cases lit : literal e with
    | none => intro _ _ _ _ _ e; cases e
    | some w => intro m a m' r w' e; cases e; exact (literal_gets q env lit k).2 n false m a m' r
  refine ((E false false k g sc).gets got).bind fun v w s' S' g' ⟨⟨e, fl, m⟩, lit⟩ => ?_
  subst e
  refine Sim.still g' (still_asBool v) fun b _ e => ⟨rfl, ?_, m⟩
  unfold mayGive
  split
  · rename_i x k; rw [lit _ k] at e; cases e; exact beq_self_eq_true b
  · rfl

theorem runBranches_plain {test : Expr → EvalM Value} {run : Env → List Stmt → EvalM Env} {e : Expr} {a b : List Stmt}
    (no : ∀ f args, e = .call f args → f ≠ "$try" ∧ f ≠ "$finally" ∧ f ≠ "$cases") : runBranches env test run e a b = (do
      let x ← (do asBool (← test e))
      Functor.discard (nested 1 (run env (if x then a else b)))
      Pure.pure env) := by
  unfold runBranches
  split
  · exact absurd rfl (no _ _ rfl).2.1
  · exact absurd rfl (no _ _ rfl).1
  · exact absurd rfl (no _ _ rfl).2.2
  · simp only [bind_assoc]

omit [NoCopies q] in
theorem plain_cond {e : Expr} (k : expr q h e = some h') : (∀ f args, e = .call f args → f ≠ "$try" ∧ f ≠ "$finally" ∧ f ≠ "$cases") ∧
    ∀ f args, stripExpr e = .call f args → f ≠ "$try" ∧ f ≠ "$finally" ∧ f ≠ "$cases" := by
  have plain : ∀ {f : Name}, plainCallee q f = true → f ≠ "$try" ∧ f ≠ "$finally" ∧ f ≠ "$cases" := by
    intro f k
    simp only [plainCallee, Bool.and_eq_true, bne_iff_ne] at k
    exact ⟨k.1.2, k.2⟩
  have right : ∀ f args, stripExpr e = .call f args → f ≠ "$try" ∧ f ≠ "$finally" ∧ f ≠ "$cases" := by
    intro f args is
    obtain ⟨a, called, e', way⟩ := call_shape k (by rw [is]; rfl)
    rw [is] at e'
    cases called with
    | method => rw [stripExpr] at e'; cases e'
    | call =>
      rw [stripExpr] at e'
      cases e'
      rcases way with ⟨-, k⟩ | ⟨_, _, _, -, k⟩ <;> exact plain (call_method k)
  exact ⟨fun f args is => right f (stripExprs args) (by rw [is, stripExpr]), right⟩

/-- The statement `if`. -/
theorem ifStep {n : Nat} (E : ExprOk q n) (B : BlockOk q n) {e : Expr} {a b : List Stmt} {x y r : After}
    (k : expr q h e = some h') (ka : (if mayGive e true then block q κ.exit h' a else some none) = some x)
    (kb : (if mayGive e false then block q κ.exit h' b else some none) = some y) (j : joinAfter (leave h' x) (leave h' y) = some r)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.ifElse e a b)) (fun N => execStmt (stripProgram q) (N + 1) false env (.ifElse
    (stripExpr e) (stripBlock a) (stripBlock b))) s S
      (Left κ r env s.store S.store) (Back κ s.store S.store) := by
  simp only [execStmt, Stmt.unmade?]
  rw [runBranches_plain (plain_cond k).1]
  simp only [runBranches_plain (plain_cond k).2]
  refine Sim.level (Sim.bind (Sim.noReturn (testCond E k g sc)) fun u u' s' S' g' ⟨e₁, may, m⟩ => ?_)
  subst e₁
  have f' := m.frame sc i f
  have key : ∀ {b : List Stmt} {x : After}, block q κ.exit h' b = some x →
      (∀ {s'' S''}, Left κ (leave h' x) env s'.store S'.store env env s'' S'' →
      Left κ r env s'.store S'.store env env s'' S'') →
      Sim t T (do Functor.discard (nested 1 (execBlock q n false env b)); Pure.pure env)
        (fun N => do Functor.discard (nested 1 (execBlock (stripProgram q) N false env (stripBlock b))); Pure.pure env) s' S'
        (Left κ r env s.store S.store) (Back κ s.store S.store) := by
    intro b x k to
    have sim := (B (t := t) (T := T) k g' m.scope i f')
    have sim := Sim.nested 1 1 (sim.mono (fun e E s S _ l => Left.leave (h :=
        h') l i m.scope.length) fun _ _ _ _ _ b => Back.more b (.of m.grown m.grown'))
    have eq : ∀ x : EvalM Env, (do Functor.discard x; Pure.pure env) = (do let _ ← x; Pure.pure env) := fun x => by
      simp only [Functor.discard, LawfulFunctor.map_const, Function.comp, bind_map_left]
    simp only [eq]
    exact sim.bind fun _ _ s'' S'' g'' l => .pure g'' ((to l).more (.of m.grown m.grown'))
  cases u' with
  | true =>
    rw [may] at ka
    simp only [ite_true] at ka ⊢
    exact key ka fun l => l.joinLeft j
  | false =>
    rw [may] at kb
    simp only [ite_true, Bool.false_eq_true, ite_false] at kb ⊢
    exact key kb fun l => l.joinRight j

theorem Sim.iterate {x : EvalM α} {y : Nat → EvalM β} {Q : Post α β} {R : RetPost} (sim : Sim t T x y s S Q R) :
    Sim t T (Interp.iterate x) (fun N => Interp.iterate (y N)) s S
      (fun u u' s' S' => u = true ∧ u' = true ∧ ∃ a b, Q a b s' S') R := by
  have run {γ : Type} (x : EvalM γ) (s : St) (t : Thunk (List Name)) (d : Nat) : (Interp.iterate x).solo (s.at t d) =
      match x.solo (s.at t d) with
      | (.ok _, m) => (.ok true, m)
      | (.error (.exited k), m) => (.ok (k == .continueLoop), { m with depth := d })
      | (.error e, m) => (.error e, m) := by
    unfold Interp.iterate
    rw [runReadBind]
    change (tryCatch (do let _ ← x; Pure.pure true) _ : EvalM Bool).solo (s.at t d) = _
    rw [runTryCatch, runReadBind]
    case exits => exact fun _ => rfl
    generalize x.solo (s.at t d) = p
    obtain ⟨r, m⟩ := p
    cases r with
    | ok a => rfl
    | error e => cases e <;> rfl
  intro d
  obtain ⟨K, h⟩ := sim d
  refine ⟨K, ?_⟩
  rw [run]
  generalize x.solo (s.at t d) = p at h ⊢
  cases h with
  | fuel => exact .fuel
  | stuck h =>
    refine .stuck fun N D hN hD => ?_
    obtain ⟨w, M, e⟩ := h N D hN hD
    exact ⟨w, M, by rw [run, e]⟩
  | ok g k h => exact .ok g ⟨rfl, rfl, _, _, k⟩ fun N D hN hD => by rw [run, h N D hN hD]
  | returned g k h =>
    refine .returned g k fun N D hN hD => ?_
    obtain ⟨D', e⟩ := h N D hN hD
    exact ⟨D', by rw [run, e]⟩
  | @hard e m k h =>
    cases e <;> first
      | exact k.elim
      | (refine .hard k fun N D hN hD => ?_
         obtain ⟨M, e, rest⟩ := h N D hN hD
         exact ⟨M, by rw [run, e], rest⟩)

/-- The rounds of a loop whose state `h` each round keeps. -/
theorem roundsStep {e : Expr} {b : List Stmt} {g₀ : Held} {x : After} (k : expr q h e = some g₀)
    (kb : (if mayGive e true then block q κ.exit g₀ b else some none) = some x) (j : joinAfter (some h)
    (leave h x) = some (some h)) {k₀ K₀ : Array Value} : ∀ {n : Nat},
    (∀ m ≤ n, ExprOk q m ∧ BlockOk q m) → ∀ {s S : St},
    Good s S → Scope s.store S.store h env → In κ env → Frame κ s.store S.store → Both κ k₀ K₀ s.store S.store →
    Sim t T (loopTest env (evalExpr q n env e) (execBlock q n false env b) (execWhile q n false env e b))
      (fun N => loopTest env (evalExpr (stripProgram q) N env (stripExpr e)) (execBlock (stripProgram q) N false env (stripBlock b))
        (execWhile (stripProgram q) N false env (stripExpr e) (stripBlock b))) s S
      (Left κ (if mayGive e false then some g₀ else none) env k₀ K₀) (Back κ k₀ K₀)
  | 0, _, s, S, _, _, _, _, _ => Sim.fuel
  | n + 1, ok, s, S, g, sc, i, f, le => by
    have eq : ∀ {test : EvalM Value} {body next : EvalM Env}, loopTest env test body next = (do
        let u ← (do asBool (← test))
        if u then do if ← Interp.iterate body then next else Pure.pure env else Pure.pure env) := by
      intro test body next; rw [loopTest_eq]; simp only [bind_assoc]
    simp only [eq]
    refine Sim.bind (Sim.noReturn ((testCond (ok _ (Nat.le_refl _)).1 k g sc))) fun u u' s' S' g' ⟨e₁, may, m⟩ => ?_
    subst e₁
    have f' := m.frame sc i f
    cases u' with
    | false =>
      rw [may]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      exact .pure g' ((m.ended sc i f).more le)
    | true =>
      rw [may] at kb
      simp only [ite_true] at kb ⊢
      have sim := ((ok _ (Nat.le_refl _)).2 (t := t) (T := T) kb g' m.scope i f')
      have sim := Sim.iterate (sim.mono (fun e E s S _ l => ((Left.leave (h := h) l i sc.length).joinRight j).more (le.trans (.of m.grown m.grown')))
        fun _ _ _ _ _ b => Back.more b (le.trans (.of m.grown m.grown')))
      refine sim.bind fun u u' s'' S'' g'' ⟨e₁, e₂, _, _, l⟩ => ?_
      subst e₁ e₂
      obtain ⟨h₁, e₁, -, -, sc'', -, f'', le''⟩ := l
      cases e₁
      refine Sim.succ ?_
      simp only [ite_true, execWhile]
      exact roundsStep k (by rw [may]; simpa only [ite_true] using kb) j (fun m hm => ok m (by omega)) g'' sc'' i f'' le''

/-- The statement `while`. -/
theorem whileStep {n : Nat} (ok : ∀ m ≤ n, ExprOk q m ∧ BlockOk q m) {e : Expr} {b : List Stmt} {a : After}
    (k : stmt q κ.exit h (.whileLoop e b) = some a)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.whileLoop e b)) (fun N => execStmt (stripProgram q) (N + 1) false env (.whileLoop
    (stripExpr e) (stripBlock b))) s S
      (Left κ a env s.store S.store) (Back κ s.store S.store) := by
  simp only [stmt, Stmt.unmade?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at k
  obtain ⟨⟨g₁, a₁⟩, -, head, j, ⟨g₂, a₂⟩, ⟨g₃, k, x, kb, e₁⟩, k'⟩ := k
  cases e₁
  split at k'
  · rename_i j'
    cases k'
    have sc' : Scope s.store S.store (head.getD h) env := by
      cases a₁ with
      | none => cases j; exact sc
      | some a₁ =>
        simp only [joinAfter, Option.map_eq_some_iff] at j
        obtain ⟨m, j, rfl⟩ := j
        obtain ⟨rfl, names⟩ := joined_some j
        exact sc.join names
    simp only [execStmt, Stmt.unmade?]
    exact Sim.level (Sim.nested 1 1 (roundsStep k kb (by simpa using j') ok g sc' i f .refl))
  · cases k'

end MojoGrimoire.Soundness.Ended
