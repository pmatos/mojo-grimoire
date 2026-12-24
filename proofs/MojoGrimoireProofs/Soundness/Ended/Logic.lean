import MojoGrimoireProofs.Soundness.Ended.OperandStep

/-!
`and` and `or`, whose second operand may not run.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program}
  {α β γ δ : Type} {c : Nat} {Q : Post α β} {R : RetPost}

/-- What `and` and `or` do once the left operand gives `v`, which `again` gives again. -/
def settle (drop : List Place → EvalM Unit) (eval : EvalM Value) (isOr : Bool) (due pre : List Place) (v : Value)
    (again : EvalM Value) : EvalM Value := do
  let decides ← (do Pure.pure ((← asTruth v) == isOr))
  if decides then do
    let w ← again
    drop due
    drop pre
    Pure.pure w
  else do
    drop pre
    eval

theorem logicWith_eq {prog : Program} {operand : Expr → EvalM Operand} {force : Operand → EvalM Value} {getter call destroy}
    {drop : List Place → EvalM Unit} {eval : Expr → EvalM Value} {isOr : Bool} {a b : Expr} {pre post : List Place}
    (test : copiedTest prog a = none) (temps : post = [] ∨ tempsIn b = []) :
    ∃ rest : Operand → EvalM Value, logicWith prog operand force getter call destroy drop eval isOr a b pre post = operand a >>= rest ∧
      (∀ v, Flat v → rest (.val v) = settle drop (eval b) isOr post pre v (Pure.pure v)) ∧
      (∀ r, ∃ g : Value → EvalM Value, rest (.loc r) = readRef r >>= g ∧ ∀ v, Flat v → g v = settle drop
      (eval b) isOr post pre v (readRef r)) ∧
      (∀ r ds, ∃ g : Value → EvalM Value, rest (.last r ds) = force (.last r ds) >>= g ∧
        ∀ v, Flat v → g v = settle drop (eval b) isOr post pre v (Pure.pure v)) := by
  have due : post.filter (fun p => !(if post.isEmpty then [] else tempsIn b).contains p) = post := by
    rcases temps with e | e <;> rw [e] <;> simp
  refine ⟨_, by unfold logicWith; rw [test], ?_, ?_, ?_⟩
  · intro v f
    cases v <;> first | exact f.elim | simp only [pure_bind, due, settle, bind_assoc]
    all_goals
      congr 1; funext w; split <;> simp
  · intro r
    refine ⟨_, by simp only [pure_bind]; rfl, ?_⟩
    intro v f
    cases v <;> first | exact f.elim | simp only [pure_bind, due, settle, bind_assoc, Bool.false_eq_true, ite_false]
  · intro r ds
    refine ⟨_, by simp only [pure_bind]; rfl, ?_⟩
    intro v f
    cases v <;> first | exact f.elim | simp only [pure_bind, due, settle, bind_assoc]
    all_goals
      congr 1; funext w; split <;> simp

theorem held_join {l : Nat} : ∀ {env : Env} {a b : Held}, a.map (·.1) = b.map (·.1) → l ∈ held (join a b) env →
    l ∈ held a env ∧ l ∈ held b env
  | [], a, b, _, m => by cases a <;> cases b <;> simp [held] at m
  | (x, d) :: env, [], b, e, m => by cases b <;> simp_all [join, held]
  | (x, d) :: env, _ :: _, [], e, m => by simp at e
  | (x, d) :: env, (y, c) :: a, (z, c') :: b, e, m => by
    simp only [List.map_cons, List.cons.injEq] at e
    simp only [join, List.zipWith_cons_cons, held] at m ⊢
    split at m
    · rename_i mark
      simp only [mark, ite_true]
      exact held_join (a := (y, c) :: a) (b := (z, c') :: b) (by simp [e]) m
    · rename_i var
      simp only [var, ite_false, List.mem_append] at m ⊢
      rcases m with m | m
      · split at m
        · rename_i both
          simp only [Bool.and_eq_true] at both
          simp only [both, ite_true]
          exact ⟨.inl m, .inl m⟩
        · cases m
      · have := held_join e.2 m
        exact ⟨.inr this.1, .inr this.2⟩

theorem joined_some {a b g : Held} (k : joined a b = some g) : g = join a b ∧ a.map (·.1) = b.map (·.1) := by
  unfold joined at k
  split at k
  · rename_i e; cases k; exact ⟨rfl, e⟩
  · cases k

theorem Moves.joinLeft {s S s' S' : Array Value} {a b g : Held} (m : Moves h a env s S s' S') (k : joined a b = some g) :
    Moves h g env s S s' S' := by
  obtain ⟨rfl, names⟩ := joined_some k
  exact m.weaken (m.scope.join names) fun l hl => (held_join names hl).1

theorem Moves.joinRight {s S s' S' : Array Value} {a b g : Held} (m : Moves h b env s S s' S') (k : joined a b = some g) :
    Moves h g env s S s' S' := by
  obtain ⟨rfl, names⟩ := joined_some k
  exact m.weaken (join_comm names ▸ m.scope.join names.symm) fun l hl => (held_join names hl).2

/-- Both ways of `and` and `or`, once the left operand gives `v`. -/
theorem settleSim {n N : Nat} (E : ExprOk q n) (hN : 8 * n + 4 ≤ N) {b : Expr} {isOr : Bool} {pre post : List Place} {g₀ decided : Held}
    (ends : drops (post ++ pre) g₀ = some decided) (f : Flat v) {again again' : EvalM Value}
    (own : Own t 0 again s fun w s' => w = v ∧ s' = s) (det : Det T 1 again' S v S)
    (way : truthOf v = some isOr ∧ h' = decided ∨ ∃ g₁ other, drops pre g₀ = some g₁ ∧ expr q g₁ b = some other ∧
    joined decided other = some h')
    (g : Good s S) (sc : Scope s.store S.store g₀ env) :
    Sim t T 4 (settle (dropAll q n env) (evalExpr q n env b) isOr post pre v again)
      (settle (dropAll (stripProgram q) N env) (evalExpr (stripProgram q) N env (stripExpr b)) isOr []
      [] v again') s S (ValQ g₀ h' env s S) := by
  unfold settle
  refine (Sim.still (Q := fun b b' s' S' => b = b' ∧ (∃ x, truthOf v = some x ∧ b = (x == isOr)) ∧ s' = s ∧ S' = S) g
    ((still_asTruth v).bind (Q := fun b => ∃ x, truthOf v = some x ∧ b = (x == isOr)) fun x e => .pure ⟨x, e,
    rfl⟩) fun a _ e => ⟨rfl, e, rfl, rfl⟩).bind
      fun d d' s' S' g ⟨e, ⟨x, tr, d'⟩, e₁, e₂⟩ => ?_
  subst e e₁ e₂
  by_cases yes : x = isOr
  · subst yes
    rw [d']
    simp only [beq_self_eq_true, ite_true]
    simp only [drops, List.foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff] at ends
    obtain ⟨g₂, k, k'⟩ := ends
    refine Sim.bindLeft own fun w st ⟨e, eq⟩ => ?_
    subst e
    rw [eq]
    refine Sim.bindLeft ((ownDropAll sc k n).weaken (Nat.zero_le _) fun _ _ h => h) fun _ st f₁ => ?_
    refine Sim.bindLeft ((ownDropAll (s := { s' with store := st }) f₁.scope k' n).weaken (Nat.zero_le _) fun _ _ h => h) fun _ st' f₂ => ?_
    refine Sim.bindRight det (by omega) (Sim.bindRight (detDropNone (by omega)) (by omega) (Sim.bindRight (detDropNone
      (by omega)) (by omega) ?_))
    have f' := f₁.trans f₂
    refine .pure (f'.good g rfl rfl) ⟨rfl, f, ?_⟩
    rcases way with ⟨-, rfl⟩ | ⟨_, _, -, -, j⟩
    · exact f'.moves
    · exact f'.moves.joinLeft j
  · have no : (x == isOr) = false := by simpa using yes
    rw [d', no]
    simp only [Bool.false_eq_true, ite_false]
    rcases way with ⟨tr', -⟩ | ⟨g₁, other, k, acc, j⟩
    · rw [tr] at tr'; cases tr'; exact absurd rfl yes
    · refine Sim.bindLeft ((ownDropAll sc k n).weaken (Nat.zero_le _) fun _ _ h => h) fun _ st f₁ => ?_
      refine Sim.bindRight (detDropNone (by omega)) (by omega) ?_
      refine ((E (by omega) false false acc (f₁.good g rfl rfl) f₁.scope).more (by omega)).weaken fun a b s₂ S₂ _ ⟨e, f, m⟩ => ?_
      exact ⟨e, f, (f₁.moves.trans m).joinRight j⟩

theorem copiedTest_none {prog : Program} {a : Expr} (plain : ∀ f args, a = .call f args → calleeMethod f = none) :
    copiedTest prog a = none := by
  have : boolTest a = none := by
    unfold boolTest
    split
    · rename_i f e; rw [plain _ _ rfl]
    · rfl
  rw [copiedTest, this]; rfl

/-- What `and` and `or` need of the check. -/
theorem logic_acc {op : BinOp} {a b : Expr} {pre post : List Place} (acc : logic q h op a b pre post = some h') :
    ∃ g l g₀ decided, operand q h a = some (g, l) ∧ afterLoad l g = some g₀ ∧ drops (post ++ pre) g₀ = some decided ∧ tempsIn b = [] ∧
      ((∃ w, literal a = some w ∧ truthOf w = some (op == .or)) ∧ h' = decided ∨
        ∃ g₁ other, drops pre g₀ = some g₁ ∧ expr q g₁ b = some other ∧ joined decided other = some h') := by
  rw [logic] at acc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
  obtain ⟨⟨g, l⟩, ka, g₀, kl, decided, kd, acc⟩ := acc
  rw [loads_cons] at kl
  simp only [Option.bind_eq_some_iff] at kl
  obtain ⟨g₀', kl, k⟩ := kl
  cases k
  split at acc
  · cases acc
  · rename_i temps
    refine ⟨g, l, g₀, decided, ka, kl, kd, by simpa using temps, ?_⟩
    split at acc
    · rename_i lit
      cases acc
      left
      refine ⟨?_, rfl⟩
      simpa [Option.bind_eq_some_iff] using lit
    · right
      simp only [Option.bind_eq_some_iff] at acc
      obtain ⟨other, ⟨g₁, k₁, k₂⟩, j⟩ := acc
      exact ⟨g₁, other, k₁, k₂, j⟩

/-- `and` and `or`, from their operands. -/
theorem logicStep {n : Nat} (E : ExprOk q n) (O : OperandOk q n) : LogicOk q (n + 1) := by
  intro N hN env h h' op a b pre post s S t T con acc g sc
  obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  obtain ⟨gₐ, l, g₀, decided, ka, kl, kd, temps, way⟩ := logic_acc acc
  have plain : (∀ f args, a = .call f args → calleeMethod f = none) ∧ ∀ f args, stripExpr a = .call f args → calleeMethod f = none := by
    rcases operand_cases ka with ⟨x, rfl, -⟩ | ⟨x, d, ds, p, ps, rfl, -⟩ | ⟨x, _, _, _, rfl, -⟩ | ⟨-, -, a', is, plain, strip, way⟩
    · simp [stripExpr]
    · simp [stripExpr]
    · simp [stripExpr]
    · constructor
      · intro f args e
        rcases way with rfl | ⟨_, _, _, rfl⟩
        · exact plain f args e
        · cases e
      · intro f args e
        rw [strip] at e
        cases is with
        | call _ => rw [stripExpr] at e; cases e; exact plain _ _ rfl
        | _ => simp [stripExpr] at e
  have lit : Gets (evalOperand q n env a) fun o => ∀ w, literal a = some w → o = .val w := by
    cases e : literal a with
    | none => exact fun _ _ _ _ _ h => by cases h
    | some w =>
      obtain ⟨_, ea⟩ := operand_expr ka e
      exact fun m o m' r w' e' => by cases e'; exact (literal_result e (literal_gets q env e ea).2 n).2 m o m' r
  obtain ⟨rest, eq, val, loc, last⟩ := logicWith_eq (prog := q) (operand := evalOperand q n env) (force := loadOperand q n env)
    (getter := loadGetter q n env) (call := (callFun q n · ·)) (destroy := destroy q n) (drop := dropAll q n env)
    (eval := evalExpr q n env) (isOr := op == .or) (b := b) (pre := pre) (post := post) (copiedTest_none plain.1) (.inr temps)
  obtain ⟨rest', eq', val', loc', -⟩ := logicWith_eq (prog := stripProgram q) (operand := evalOperand (stripProgram q) N env)
    (force := loadOperand (stripProgram q) N env) (getter := loadGetter (stripProgram q) N env) (call := (callFun (stripProgram q) N · ·))
    (destroy := destroy (stripProgram q) N) (drop := dropAll (stripProgram q) N env)
    (eval := evalExpr (stripProgram q) N env) (isOr := op == .or) (b := stripExpr b) (pre := []) (post :=
    []) (copiedTest_none plain.2) (.inl rfl)
  simp only [evalLogic]
  rw [eq, eq']
  refine .leftNested 2 (.rightNested 2 (c := 14) ?_)
  refine (((O (by omega) ka g sc).gets lit).more (by omega)).bind fun o O₁ s₁ S₁ g₁ ⟨⟨p, m⟩, lit⟩ => ?_
  -- What is left once both runs have the value.
  have settled {s₂ : St} {v : Value} (f : Flat v) (fw : Fewer gₐ g₀ env S₁.store s₁.store s₂.store) (o₂ : s₂.output = s₁.output)
      (y : s₂.system = s₁.system) (lit : ∀ w, literal a = some w → v = w) {again again' : EvalM Value}
      (own : Own t 0 again s₂ fun w s' => w = v ∧ s' = s₂) (det : Det T 1 again' S₁ v S₁) :
      Sim t T 14 (settle (dropAll q n env) (evalExpr q n env b) (op == .or) post pre v again)
        (settle (dropAll (stripProgram q) N env) (evalExpr (stripProgram q) N env (stripExpr b)) (op == .or) [] [] v again') s₂ S₁
        (ValQ h h' env s S) := by
    refine ((settleSim E (by omega) kd f own det ?_ (fw.good g₁ o₂ y) fw.scope).more (by omega)).weaken
      fun a b s' S' _ ⟨e, f, m'⟩ => ⟨e, f, (m.trans fw.moves).trans m'⟩
    rcases way with ⟨⟨w, lw, tw⟩, e⟩ | way
    · rw [lit w lw]; exact .inl ⟨tw, e⟩
    · exact .inr way
  -- The other run reads the place or has the value.
  have other {s₂ : St} {v : Value} (f : Flat v) (r : Gives S₁.store O₁ v) {x : EvalM Value}
      (next : ∀ again', Det T 1 again' S₁ v S₁ → Sim t T 14 x (settle (dropAll (stripProgram q) N env)
        (evalExpr (stripProgram q) N env (stripExpr b)) (op == .or) [] [] v again') s₂ S₁ (ValQ h h' env s S)) (nl :
        ∀ r ds, O₁ ≠ .last r ds) :
      Sim t T 14 x (rest' O₁) s₂ S₁ (ValQ h h' env s S) := by
    rcases r with rfl | ⟨r, rfl | ⟨ds, rfl⟩, path, cell⟩
    · rw [val' v f]; exact next _ .pure
    · obtain ⟨g', e, e'⟩ := loc' r
      rw [e]
      refine Sim.bindRight (detRead path cell f true) (by omega) ?_
      rw [e' v f]
      exact next _ (Det.more (detRead path cell f true) (by omega))
    · exact absurd rfl (nl _ _)
  have O₁_last : ∀ r ds, O₁ ≠ .last r ds := by
    intro r ds e
    subst e
    cases l with
    | none => obtain ⟨_, _, _, e | ⟨_, e, _⟩⟩ := p <;> cases e
    | some l => obtain ⟨_, _, _, e, _⟩ := p; cases e
  have readable {w : Value} (r : Readable S₁.store O₁ w) : Gives S₁.store O₁ w := by
    rcases r.2 with r | ⟨r, e, path, cell⟩
    · exact .inl r
    · exact .inr ⟨r, .inl e, path, cell⟩
  cases l with
  | none =>
    cases kl
    obtain ⟨w, f, rfl, r⟩ := id p
    rw [val w f]
    refine other f (p.gives (.inl rfl)) (fun again' det => ?_) O₁_last
    exact settled f (.refl m.scope) rfl rfl (fun w' e => by cases lit w' e; rfl) (.pure ⟨rfl, rfl⟩) det
  | some l =>
    obtain ⟨x, look, path, rfl, o'⟩ := id p
    rcases o' with rfl | ⟨rfl, noEnds⟩
    · obtain ⟨g', e, e'⟩ := last x.ref l.ends
      rw [e]
      refine Sim.bindLeft ((ownLoad m.scope p kl n).weaken (Nat.zero_le _) fun _ _ h => h) fun w st ⟨r, fw⟩ => ?_
      rw [e' w r.1]
      refine other r.1 (readable r) (fun again' det => ?_) O₁_last
      exact settled r.1 fw rfl rfl (fun w' e => by cases lit w' e) (.pure ⟨rfl, rfl⟩) det
    · obtain ⟨g', e, e'⟩ := loc x.ref
      rw [e]
      simp only [afterLoad, Late.load, noEnds, Option.bind_eq_bind, Option.bind_eq_some_iff] at kl
      obtain ⟨g₂, k, k'⟩ := kl
      cases k'
      obtain ⟨rfl, k⟩ := read_some k
      obtain ⟨x', w, at1, cell⟩ := m.scope.at1 k
      cases look.symm.trans at1.look
      refine Sim.bindLeft (detRead path cell at1.flat true).own fun w' st ⟨e₁, e₂⟩ => ?_
      rw [e₂, e₁, e' w at1.flat]
      refine other at1.flat (.inr ⟨_, .inl rfl, path, at1.cell⟩) (fun again' det => ?_) O₁_last
      exact settled at1.flat (.refl m.scope) rfl rfl (fun w' e => by cases lit w' e) (detRead path cell at1.flat true).own det

end MojoGrimoire.Soundness.Ended
