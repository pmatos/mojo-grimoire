import MojoGrimoireProofs.Soundness.Ended.Release

/-!
What a `return` ends on its way out of a block.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog]
  {α β : Type}

theorem run_unwind {release : Env → EvalM Unit} {destroy : Value → EvalM Unit} {drop : List Place → EvalM Unit} {st : Stmt}
    {rest : List Stmt} {step : EvalM Env} {d d' : Nat} {r : Result} (e : step.solo (s.at t d) = (.error (.returned r), s'.at t d')) :
    (unwindStep env release destroy drop st rest step).solo (s.at t d) = (do
      (unwindOrder env).2.reverse.forM fun b => release [b]
      let later := (← get).deferred
      modify ({ · with deferred := [] })
      later.forM destroy
      release (unwindOrder env).1
      throw (.returned r) : EvalM Env).solo (s'.at t d) := by
  unfold unwindStep
  rw [runReadBind]
  change (tryCatch step _ : EvalM Env).solo (s.at t d) = _
  rw [runTryCatch, e]
  case exits => exact fun _ => rfl
  simp only []
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, bind_pure_unit]
  rfl

theorem run_unwind_other {release : Env → EvalM Unit} {destroy : Value → EvalM Unit} {drop : List Place → EvalM Unit} {st : Stmt}
    {rest : List Stmt} {step : EvalM Env} {m : Machine} (no : ∀ r m', step.solo m ≠ (.error (.returned r), m'))
    (no' : ∀ r u m', step.solo m ≠ (.error (.raised r u), m')) :
    (unwindStep env release destroy drop st rest step).solo m = step.solo m := by
  unfold unwindStep
  rw [runReadBind]
  change (tryCatch step _ : EvalM Env).solo m = _
  rw [runTryCatch]
  case exits => exact fun _ => rfl
  generalize step.solo m = p at no no' ⊢
  obtain ⟨r, m'⟩ := p
  cases r with
  | ok a => rfl
  | error e =>
    cases e with
    | returned r => exact absurd rfl (no _ _)
    | raised r => exact absurd rfl (no' _ _ _)
    | _ => rfl

/-- A step that no `return` and no error of the program ends is all that runs. -/
theorem run_unwind_else {release : Env → EvalM Unit} {destroy : Value → EvalM Unit} {drop : List Place → EvalM Unit}
    {st : Stmt} {rest : List Stmt} {step : EvalM Env} {m : Machine} {p : Except Signal Env × Machine} (e : step.solo m = p)
    (no : ∀ r m', p ≠ (.error (.returned r), m')) (no' : ∀ r u m', p ≠ (.error (.raised r u), m')) :
    (unwindStep env release destroy drop st rest step).solo m = p := by
  subst e
  exact run_unwind_other no no'

/-- The variables that `unwindOrder` ends are variables of the scope. -/
theorem unwindOrder_sub (env : Env) : (∀ p ∈ (unwindOrder env).1, p ∈ env) ∧ ∀ p ∈ (unwindOrder env).2, p ∈ env := by
  have part {f : Name × Binding → Bool} {xs a b : Env} (e : xs.partition f = (a, b)) : (∀ p ∈ a, p ∈ xs) ∧ ∀ p ∈ b, p ∈ xs := by
    rw [List.partition_eq_filter_filter] at e
    cases e
    exact ⟨fun p hp => (List.mem_filter.mp hp).1, fun p hp => (List.mem_filter.mp hp).1⟩
  unfold unwindOrder
  generalize e : (env.takeWhile (·.1 != "$scope")).partition _ = r
  obtain ⟨results, scope⟩ := r
  have sub := part e
  have all : ∀ p ∈ env.takeWhile (·.1 != "$scope"), p ∈ env := fun p hp => (List.takeWhile_sublist _).subset hp
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · exact all p (sub.2 p ((List.takeWhile_sublist _).subset (List.mem_reverse.mp hp)))
  · rcases List.mem_append.mp hp with hp | hp
    · exact all p (sub.2 p (List.mem_of_mem_drop hp))
    · exact all p (sub.1 p hp)

/-- What a `return` ends on its way. -/
def cleanup (prog : Program) (n : Nat) (env : Env) : EvalM Unit := do
  (unwindOrder env).2.reverse.forM fun b => destroyOwned prog n [b]
  let later := (← get).deferred
  modify ({ · with deferred := [] })
  later.forM (destroy prog n)
  destroyOwned prog n (unwindOrder env).1

theorem ownCleanup (prog : Program) (n : Nat) (fit : Fit env s.store)
    (plain : ∀ (l : Nat) v, s.store[l]? = some v → isStruct v = false → Plain v) :
    Own t (cleanup prog n env) s fun _ s' => Purged (Owned env) s.store s'.store := by
  have each : ∀ (bs : Env) (s : St), (∀ p ∈ bs, p ∈ env) → Fit env s.store → (∀ (l : Nat) v, s.store[l]? = some v → isStruct v = false → Plain v) →
      Own t (bs.forM fun b => destroyOwned prog n [b]) s fun _ s' => Purged (Owned env) s.store s'.store := by
    intro bs
    induction bs with
    | nil => intro s _ _ _; exact .pure .refl
    | cons b bs ih =>
      intro s sub fit plain
      have sub' : ∀ p ∈ [b], p ∈ env := fun p hp => by
        rw [List.mem_singleton] at hp; subst hp; exact sub _ (.head _)
      refine Own.and ((ownDestroyOwned prog n (fit_sub fit sub' .refl) (L := Owned env) (fun l ⟨p, hp, o⟩ =>
        ⟨p, sub' p hp, o⟩) plain)) fun _ st p => ?_
      refine (ih { s with store := st } (fun p hp => sub p (.tail _ hp)) ?_ (p.plain plain)).weaken fun _ _ p' => p.trans p'
      exact fit_sub fit (fun _ h => h) p.grown
  have sub := unwindOrder_sub env
  unfold cleanup
  refine (each _ s (fun p hp => sub.2 p (List.mem_reverse.mp hp)) fit plain).and fun _ st p => ?_
  have last := ownDestroyOwned (t := t) (s := { s with store := st }) prog n
    (fit_sub fit sub.1 p.grown) (L := Owned env) (fun l ⟨p, hp, o⟩ => ⟨p, sub.1 p hp, o⟩) (p.plain plain)
  exact Own.weaken (P := fun _ s' => Purged (Owned env) st s'.store) last fun _ _ p' => p.trans p'

theorem detCleanup (prog : Program) (fit : Fit env S.store)
    (plain : ∀ (l : Nat) v, S.store[l]? = some v → isStruct v = false → Plain v) :
    ∃ st, Det T (fun n => cleanup prog n env) S () { S with store := st } ∧ Purged (Owned env) S.store st := by
  have each : ∀ (bs : Env) (S : St), (∀ p ∈ bs, p ∈ env) → Fit env S.store → (∀ (l : Nat) v, S.store[l]? = some v → isStruct v = false → Plain v) →
      ∃ st, Det T (fun n => bs.forM fun b => destroyOwned prog n [b]) S () { S with store := st } ∧ Purged (Owned env) S.store st := by
    intro bs
    induction bs with
    | nil => intro S _ _ _; exact ⟨S.store, .pure, .refl⟩
    | cons b bs ih =>
      intro S sub fit plain
      have sub' : ∀ p ∈ [b], p ∈ env := fun p hp => by
        rw [List.mem_singleton] at hp; subst hp; exact sub _ (.head _)
      obtain ⟨st, d, p⟩ := detDestroyOwned (T := T) prog (fit_sub fit sub' .refl) (L := Owned env) (fun l
          ⟨p, hp, o⟩ => ⟨p, sub' p hp, o⟩) plain
      obtain ⟨st', d', p'⟩ := ih { S with store := st } (fun p hp => sub p (.tail _ hp))
        (fit_sub fit (fun _ h => h) p.grown) (p.plain plain)
      exact ⟨st', d.bind d', p.trans p'⟩
  have sub := unwindOrder_sub env
  obtain ⟨st, d, p⟩ := each _ S (fun p hp => sub.2 p (List.mem_reverse.mp hp)) fit plain
  obtain ⟨st', d', p'⟩ := detDestroyOwned (T := T) (S := { S with store := st }) prog
    (fit_sub fit sub.1 p.grown) (L := Owned env) (fun l ⟨p, hp, o⟩ => ⟨p, sub.1 p hp, o⟩) (p.plain plain)
  exact ⟨st', d.bind d', p.trans p'⟩

omit [NoCopies q] [NoCopies prog] in
/-- A step of a block, whose `return` ends the variables of the scope. -/
theorem Sim.unwind {step : EvalM Env} {step' : Nat → EvalM Env} {n : Nat} {drop : List Place → EvalM Unit}
    {drop' : Nat → List Place → EvalM Unit} {st st' : Stmt} {rest rest' : List Stmt}
    {Q : Post Env Env} {R R' : RetPost} (sim : Sim t T step step' s S Q R)
    (after : ∀ r r' s' S', Good s' S' → R r r' s' S' → (Fit env s'.store ∧ Fit env S'.store) ∧ ∀ a A, Purged (Owned env) s'.store a →
    Purged (Owned env) S'.store A →
      R' r r' { s' with store := a } { S' with store := A }) :
    Sim t T (unwindStep env (destroyOwned q n) (destroy q n) drop st rest step)
      (fun N => unwindStep env (destroyOwned prog N) (destroy prog N) (drop' N) st' rest' (step' N)) s S Q R' := by
  intro d
  obtain ⟨K, run⟩ := sim d
  generalize e : step.solo (s.at t d) = p at run
  cases run with
  | fuel => rw [run_unwind_else e (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)]; exact ⟨0, .fuel⟩
  | stuck run =>
    refine ⟨K, .stuck fun N D hN hD => ?_⟩
    obtain ⟨w, M, e'⟩ := run N D hN hD
    exact ⟨w, M, run_unwind_else e' (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)⟩
  | ok g k run =>
    rw [run_unwind_else e (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)]
    exact ⟨K, .ok g k fun N D hN hD => run_unwind_else (run N D hN hD) (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)⟩
  | @hard x m k run =>
    have no : (∀ r, x ≠ .returned r) ∧ ∀ r u, x ≠ .raised r u := by cases x <;> first | exact k.elim | simp
    rw [run_unwind_else e (by intro _ _ h; cases h; exact no.1 _ rfl) (by intro _ _ _ h; cases h; exact no.2 _ _ rfl)]
    refine ⟨K, .hard k fun N D hN hD => ?_⟩
    obtain ⟨M, e', rest⟩ := run N D hN hD
    exact ⟨M, run_unwind_else e' (by intro _ _ h; cases h; exact no.1 _ rfl) (by intro _ _ _ h; cases h; exact no.2 _ _ rfl), rest⟩
  | @returned r r' s' S' d' g k run =>
    rw [run_unwind e]
    obtain ⟨fit, k⟩ := after _ _ _ _ g k
    have both (m : Machine) (prog : Program) (n : Nat) (r : Result) : (do
        (unwindOrder env).2.reverse.forM fun b => destroyOwned prog n [b]
        let later := (← get).deferred
        modify ({ · with deferred := [] })
        later.forM (destroy prog n)
        destroyOwned prog n (unwindOrder env).1
        throw (.returned r) : EvalM Env).solo m = (cleanup prog n env >>= fun _ => (throw (.returned r) : EvalM Env)).solo m := by
      unfold cleanup
      simp only [bind_assoc]
    rw [both, runReadBind]
    rcases ownCleanup (t := t) q n fit.1 g.left d with ⟨m, e⟩ | ⟨_, a, e, p⟩
    · rw [e]; exact ⟨0, .fuel⟩
    · obtain ⟨A, ⟨K', det⟩, P⟩ := detCleanup (T := T) prog fit.2 g.right
      rw [e]
      refine ⟨max K K', .returned (s := { s' with store := a }) (S := { S' with store := A }) ⟨g.output, g.system, ?_,
        p.plain g.left, P.plain g.right⟩ (k a A p P) fun N D hN hD => ?_⟩
      · exact p.size.trans (g.size.trans P.size.symm)
      · obtain ⟨D', e'⟩ := run N D (by omega) (by omega)
        exact ⟨D, by rw [run_unwind e', both, runReadBind, det N D (by omega) (by omega)]; rfl⟩

end MojoGrimoire.Soundness.Ended
