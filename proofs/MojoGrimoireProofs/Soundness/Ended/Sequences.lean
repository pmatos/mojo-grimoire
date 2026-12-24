import MojoGrimoireProofs.Soundness.Ended.CallArguments

/-!
A sequence of operands in both runs: those of `print`, of a list method and of a
list literal are evaluated in turn and then read in turn.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program} [NoCopies q]
  {α β γ : Type} {Q : Post α β}

/-- The operands of a sequence in both runs, where `At x o` says that the item `x` holds the operand `o`. -/
inductive Opers (At : α → Operand → Prop) (s S : Array Value) (h : Held) (env : Env) : List (Option Late) → List α → List α → Prop
  | nil : Opers At s S h env [] [] []
  | cons {l : Option Late} {x X : α} {o O : Operand} {ls : List (Option Late)} {xs Xs : List α} : At x o → At X O → Pair s S h env l o O →
      Opers At s S h env ls xs Xs → Opers At s S h env (l :: ls) (x :: xs) (X :: Xs)

theorem Opers.ranks {At : α → Operand → Prop} {s S : Array Value} {ls : List (Option Late)} {xs Xs : List α} {rank : α → Nat}
    (same : ∀ x o, At x o → o.rank = 2 → rank x = 2) (ps : Opers At s S h env ls xs Xs) :
    xs.all (rank · == 2) = true ∧ Xs.all (rank · == 2) = true := by
  induction ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons a A p _ ih =>
    rw [List.all_cons, List.all_cons, ih.1, ih.2, Bool.and_true, Bool.and_true]
    exact ⟨beq_iff_eq.mpr (same _ _ a p.ranks.1), beq_iff_eq.mpr (same _ _ A p.ranks.2.1)⟩

theorem loadFirst_two {rank : α → Nat} {load : α → EvalM β} {xs : List α} {stage : α → EvalM (Option α)}
    (all : xs.all (rank · == 2) = true) : loadFirst rank load xs (stage := stage) = xs.mapM load := by
  unfold loadFirst
  simp only [all, ite_true]

omit [NoCopies q] in
/-- The operands are evaluated in turn. -/
theorem operandsStep {n : Nat} (O : OperandOk q n) {At : α → Operand → Prop} {f : Expr → EvalM α} {f' : Nat → Expr → EvalM α}
    (args : List Expr) : ∀ {h h' : Held} {ls : List (Option Late)}
    (_ : written q h args = some (h', ls))
    (_ : ∀ e ∈ args, ∀ {h h' : Held} {l : Option Late} {s S : Array Value}, operand q h e = some (h', l) → Scope s S h env →
      (∃ mk : Operand → α, f e = (do Pure.pure (mk (← evalOperand q n env e))) ∧ ∀ o, At (mk o) o) ∧
      ∃ mk : Operand → α, (∀ N, f' N (stripExpr e) = (do Pure.pure (mk (← evalOperand (stripProgram q) N env (stripExpr e))))) ∧ ∀ o, At (mk o) o)
    {s S : St} (_ : Good s S) (_ : Scope s.store S.store h env),
    Sim t T (args.mapM f) (fun N => (stripExprs args).mapM (f' N)) s S
      fun os Os s' S' => Opers At s'.store S'.store h' env ls os Os ∧ Moves h h' env s.store S.store s'.store S'.store := by
  induction args with
  | nil =>
    intro h h' ls k _ s S g sc
    rw [written] at k; cases k
    rw [stripExprs]
    simp only [List.mapM_nil]
    exact .pure g ⟨.nil, .refl sc⟩
  | cons a args ih =>
    intro h h' ls k each s S g sc
    rw [written] at k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨⟨h₁, l⟩, k₁, ⟨h₂, ls'⟩, k₂, e⟩ := k
    cases e
    obtain ⟨⟨mk, left, is⟩, mk', right, is'⟩ := each a (.head _) k₁ sc
    rw [stripExprs]
    simp only [List.mapM_cons, left, right, bind_assoc, pure_bind]
    refine (O k₁ g sc).bind fun o o' s' S' g ⟨p, m⟩ => ?_
    refine (ih k₂ (fun e m => each e (.tail _ m)) g m.scope).bind fun os Os s' S' g ⟨ps, m'⟩ => ?_
    exact .pure g ⟨.cons (is o) (is' o') (p.move m') ps, m.trans m'⟩

theorem Opers.grown {At : α → Operand → Prop} {s s' S : Array Value} {ls : List (Option Late)} {xs Xs : List α}
    (ps : Opers At s S h env ls xs Xs) (g : Grown s s') : Opers At s' S h env ls xs Xs := by
  induction ps with
  | nil => exact .nil
  | cons a A p _ ih => exact .cons a A (p.grown g) ih

/-- The operands are read in turn. -/
theorem loadsStep {At : α → Operand → Prop} {f : α → EvalM β} {f' : Nat → α → EvalM γ} {P : β → Value → Prop} {P' : γ → Value → Prop} {g : Held}
    (one : ∀ {l : Option Late} {x X : α} {o O : Operand} {h h' : Held} {s S : St}, At x o → At X O → Good s S → Scope s.store S.store h env →
      Pair s.store S.store g env l o O → afterLoad l h = some h' →
      Sim t T (f x) (fun N => f' N X) s S fun a A s' S' => (∃ w, Flat w ∧ P a w ∧ P' A w) ∧ S' = S ∧ Fewer h h' env S.store s.store s'.store)
    {ls : List (Option Late)} {xs Xs : List α} : ∀ {h h' : Held} {s S : St} (_ : Opers At s.store S.store g env ls xs Xs) (_ : Good s S)
    (_ : Scope s.store S.store h env) (_ : loads ls h = some h'),
    Sim t T (xs.mapM f) (fun N => Xs.mapM (f' N)) s S fun as As s' S' =>
      (∃ ws : List Value, ws.length = ls.length ∧ (∀ w ∈ ws, Flat w) ∧ Each P as ws ∧ Each P' As ws) ∧ S' = S ∧ Fewer h h' env S.store s.store s'.store := by
  suffices all : ∀ {s₀ S₀ : Array Value}, Opers At s₀ S₀ g env ls xs Xs → ∀ {h h' : Held} {s S : St}, S.store = S₀ → Grown s₀ s.store → Good s S →
      Scope s.store S.store h env → loads ls h = some h' → Sim t T (xs.mapM f) (fun N => Xs.mapM (f' N)) s S fun as As s' S' =>
        (∃ ws : List Value, ws.length = ls.length ∧ (∀ w ∈ ws, Flat w) ∧ Each P as ws ∧ Each P' As ws) ∧ S' = S ∧
          Fewer h h' env S.store s.store s'.store from
    fun {_ _ _ _} ps => all ps rfl .refl
  intro s₀ S₀ ps
  induction ps with
  | nil =>
    intro h h' s S _ _ good sc k
    cases k
    simp only [List.mapM_nil]
    exact .pure good ⟨⟨[], rfl, by simp, .nil, .nil⟩, rfl, .refl sc⟩
  | cons a A p _ ih =>
    intro h h' s S e grown good sc k
    subst e
    rw [loads_cons, Option.bind_eq_some_iff] at k
    obtain ⟨h₁, k, k'⟩ := k
    simp only [List.mapM_cons]
    refine (one a A good sc (p.grown grown) k).bind fun a A s₁ S₁ good₁ ⟨⟨w, fl, r, r'⟩, e₁, f⟩ => ?_
    subst e₁
    refine (ih rfl (grown.trans f.grown) good₁ f.scope k').bind fun as As s₂ S₂ good₂ ⟨⟨ws, len, fls, rs, rs'⟩, e₂, f'⟩ => ?_
    subst e₂
    exact .pure good₂ ⟨⟨w :: ws, by simp [len], List.forall_mem_cons.mpr ⟨fl, fls⟩, .cons r rs, .cons r' rs'⟩, rfl, f.trans f'⟩

/-- The operand `o` read, where a place is read as it is. -/
def readOf (load : Operand → EvalM Value) : Operand → EvalM Value
  | .loc r => readRef r
  | o => load o

theorem Sim.leftUnnest {x : EvalM α} {y : Nat → EvalM β} (sim : Sim t T (Interp.nested 1 x) y s S Q) : Sim t T x y s S Q := by
  intro d
  obtain ⟨K, sim⟩ := sim (d + 1)
  refine ⟨K, ?_⟩
  rw [run_nested (by omega)] at sim
  simp only [Nat.add_sub_cancel] at sim
  generalize x.solo (s.at t d) = p at sim ⊢
  obtain ⟨r | a, M⟩ := p
  · simp only at sim
    generalize e : ((.error r, M) : Except Signal α × Machine) = p at sim
    cases sim with
    | fuel => cases e; exact .fuel
    | stuck h => exact .stuck h
    | ok => cases e
    | returned _ q => cases q
    | hard k h => cases e; exact .hard k h
  · simp only at sim
    generalize e : ((.ok a, { M with depth := M.depth + 1 }) : Except Signal α × Machine) = p at sim
    cases sim with
    | fuel => cases e
    | stuck h => exact .stuck h
    | @ok a' b s' S' g q h =>
      have e₂ : { M with depth := M.depth + 1 } = s'.at t (d + 1) := congrArg Prod.snd e
      have e₁ : a = a' := by injection congrArg Prod.fst e
      subst e₁
      have : M = s'.at t d := by
        cases M
        simp only [St.at, Machine.mk.injEq, Nat.add_right_cancel_iff] at e₂
        simp [St.at, e₂]
      rw [this]
      exact .ok g q h
    | returned _ q => cases q
    | hard k h => cases e

theorem Sim.ownedLeft {x : EvalM Value} {y : Nat → EvalM β} {Q : Post Value β} (sim : Sim t T (x >>= ownMemory) y s S Q) :
    Sim t T x y s S Q := by
  intro d
  obtain ⟨K, sim⟩ := sim d
  refine ⟨K, ?_⟩
  obtain ⟨state, is⟩ := run_owning (y := x) (m := s.at t d)
  generalize (x >>= ownMemory).solo (s.at t d) = p at sim state is
  generalize x.solo (s.at t d) = p' at state is ⊢
  obtain ⟨r', M'⟩ := p'
  cases sim with
  | fuel => cases state; cases r' <;> cases is; exact .fuel
  | stuck h => exact .stuck h
  | @ok a b s' S' g q h =>
    cases state
    cases r' with
    | error e => cases is
    | ok v =>
      have : s'.book.entries = #[] := s'.quiet.entries
      simp only [this, Array.isEmpty_empty, ite_true, Except.ok.injEq] at is
      subst is
      exact .ok g q h
  | returned _ q => cases q
  | hard k h => cases state; cases r' <;> cases is; exact .hard k h

theorem loadOperand_loc {prog : Program} [NoCopies prog] (n : Nat) (r : Ref) :
    loadOperand prog (n + 1) env (.loc r) = nested 1 ((readRef r : EvalM Value) >>= ownMemory) := by
  simp only [loadOperand, copied_own]

/-- An operand is read alike in both runs. -/
theorem simReadOf {q' : Program} [NoCopies q'] {l : Option Late} {o O : Operand} {g : Held} (good : Good s S)
    (sc : Scope s.store S.store h env) (p : Pair s.store S.store g env l o O) (k : afterLoad l h = some h') (n : Nat) :
    Sim t T (readOf (loadOperand q n env) o) (fun N => readOf (loadOperand q' N env) O) s S fun v w s' S' =>
      v = w ∧ Flat v ∧ S' = S ∧ Fewer h h' env S.store s.store s'.store := by
  have left : Sim t T (readOf (loadOperand q n env) o) (fun N => loadOperand q' N env O) s S fun v w s' S' =>
      v = w ∧ Flat v ∧ S' = S ∧ Fewer h h' env S.store s.store s'.store := by
    unfold readOf
    split
    · have := simLoad (t := t) (T := T) (q := q) (q' := q') good sc p k 1
      rw [loadOperand_loc] at this
      exact this.leftUnnest.ownedLeft
    · exact simLoad good sc p k n
  by_cases loc : ∃ r, O = .loc r
  · obtain ⟨r, rfl⟩ := loc
    have := left.up
    simp only [loadOperand_loc] at this
    exact this.unnest.owned
  · have : ∀ N, readOf (loadOperand q' N env) O = loadOperand q' N env O := by
      intro N; unfold readOf; split
      · exact absurd ⟨_, rfl⟩ loc
      · rfl
    simp only [this]
    exact left

/-- The operand `o` read, where the value of a place is copied. -/
def readOwn (load : Operand → EvalM Value) : Operand → EvalM Value
  | .loc r => (readRef r : EvalM Value) >>= ownMemory
  | o => load o

/-- An operand is copied alike in both runs. -/
theorem simReadOwn {q' : Program} [NoCopies q'] {l : Option Late} {o O : Operand} {g : Held} (good : Good s S)
    (sc : Scope s.store S.store h env) (p : Pair s.store S.store g env l o O) (k : afterLoad l h = some h') (n : Nat) :
    Sim t T (readOwn (loadOperand q n env) o) (fun N => readOwn (loadOperand q' N env) O) s S fun v w s' S' =>
      v = w ∧ Flat v ∧ S' = S ∧ Fewer h h' env S.store s.store s'.store := by
  have both := simReadOf (t := t) (T := T) (q := q) (q' := q') good sc p k n
  have left : Sim t T (readOwn (loadOperand q n env) o) (fun N => readOf (loadOperand q' N env) O) s S fun v w s' S' =>
      v = w ∧ Flat v ∧ S' = S ∧ Fewer h h' env S.store s.store s'.store := by
    cases o <;> first | exact both.owningLeft | exact both
  cases O <;> first | exact left.owning | exact left

end MojoGrimoire.Soundness.Ended
