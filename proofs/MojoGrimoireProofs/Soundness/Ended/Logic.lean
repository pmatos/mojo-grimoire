import MojoGrimoireProofs.Soundness.Ended.Temporaries

/-!
`and` and `or`, whose second operand may not run.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program} [NoCopies q]
  {α β γ δ : Type} {Q : Post α β} {R : RetPost}

/-- What `and` and `or` do once the left operand gives `v`, which `again` gives again, and `discard` destroys. -/
def settle (drop : List Place → EvalM Unit) (eval : EvalM Value) (isOr : Bool) (due pre : List Place) (v : Value)
    (again : EvalM Value) (discard : EvalM Unit) : EvalM Value := do
  let decides ← (do Pure.pure ((← asTruth v) == isOr))
  if decides then do
    let w ← again
    drop due
    drop pre
    Pure.pure w
  else do
    discard
    drop pre
    eval

theorem logicWith_eq {prog : Program} {operand : Expr → EvalM Operand} {force : Operand → EvalM Value} {getter call destroy}
    {drop : List Place → EvalM Unit} {eval : Expr → EvalM Value} {isOr : Bool} {a b : Expr} {pre post : List Place}
    (test : copiedTest prog a = none) (temps : post = [] ∨ tempsIn b = []) :
    ∃ rest : Operand → EvalM Value, logicWith prog operand force getter call destroy drop eval isOr a b pre post = operand a >>= rest ∧
      (∀ v, Flat v → (∀ es c, v ≠ .list es c) → rest (.val v) = settle drop (eval b) isOr post pre v (Pure.pure v) (Pure.pure ())) ∧
      (∀ es c, rest (.val (.list es c)) = (alloc (.list es c) : EvalM Ref) >>= fun r => settle drop (eval b) isOr post pre (.list es c) (take r)
        (do destroy (← take r))) ∧
      ∀ r, ∃ g : Value → EvalM Value, rest (.loc r) = (readRef r : EvalM Value) >>= g ∧ ∀ v, Flat v → g v = settle drop
        (eval b) isOr post pre v (readRef r) (Pure.pure ()) := by
  have due : post.filter (fun p => !(if post.isEmpty then [] else tempsIn b).contains p) = post := by
    rcases temps with e | e <;> rw [e] <;> simp
  refine ⟨_, by unfold logicWith; rw [test], ?_, ?_, ?_⟩
  · intro v f no
    cases v <;> first
      | (simp [Flat] at f; done)
      | exact absurd rfl (no _ _)
      | simp only [pure_bind, due, settle, bind_assoc]
    all_goals
      congr 1; funext w; split <;> simp
  · intro es c
    simp only [due, settle, bind_assoc, pure_bind, ite_true]
  · intro r
    refine ⟨_, by simp only [pure_bind]; rfl, ?_⟩
    intro v f
    cases v <;> first
      | (simp [Flat] at f; done)
      | simp only [pure_bind, due, settle, bind_assoc, Bool.false_eq_true, ite_false]

theorem held_join {l : Nat} : ∀ {env : Env} {a b : Held}, Ended.names a = Ended.names b → l ∈ held (join a b) env →
    l ∈ held a env ∧ l ∈ held b env
  | [], a, b, _, m => by cases a <;> cases b <;> simp [held] at m
  | (x, d) :: env, [], b, e, m => by cases b <;> simp_all [join, held]
  | (x, d) :: env, _ :: _, [], e, m => by simp [Ended.names] at e
  | (x, d) :: env, (y, c) :: a, (z, c') :: b, e, m => by
    simp only [Ended.names, List.map_cons, List.cons.injEq] at e
    simp only [join, List.zipWith_cons_cons, held] at m ⊢
    split at m
    · rename_i mark
      simp only [mark, ite_true]
      exact held_join (a := (y, c) :: a) (b := (z, c') :: b) (by simp [Ended.names, e]) m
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

theorem joined_some {a b g : Held} (k : joined a b = some g) : g = join a b ∧ Ended.names a = Ended.names b := by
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

omit [NoCopies q] in
/-- Both ways of `and` and `or`, once the left operand gives `v`. -/
theorem settleSim {n : Nat} (E : ExprOk q n) {b : Expr} {isOr : Bool} {pre post : List Place} {g₀ decided : Held}
    (ends : drops (post ++ pre) g₀ = some decided) (f : Flat v) {again : EvalM Value} {again' : Nat → EvalM Value} {discard : EvalM Unit}
    {discard' : Nat → EvalM Unit} {s₁ S₁ : St} (own : Own t again s fun w s' => w = v ∧ s' = s₁) (det : Det T again' S v S₁)
    (ownRid : Own t discard s fun _ s' => s' = s₁) (detRid : Det T discard' S () S₁)
    (way : truthOf v = some isOr ∧ h' = decided ∨ ∃ g₁ other, drops pre g₀ = some g₁ ∧ expr q g₁ b = some other ∧
    joined decided other = some h')
    (g : Good s S) (g₁ : Good s₁ S₁) (sc : Scope s₁.store S₁.store g₀ env) :
    Sim t T (settle (dropAll q n env) (evalExpr q n env b) isOr post pre v again discard)
      (fun N => settle (dropAll (stripProgram q) N env) (evalExpr (stripProgram q) N env (stripExpr b)) isOr []
      [] v (again' N) (discard' N)) s S (ValQ g₀ h' env s₁ S₁) := by
  unfold settle
  refine (Sim.still (Q := fun b b' s' S' => b = b' ∧ (∃ x, truthOf v = some x ∧ b = (x == isOr)) ∧ s' = s ∧ S' = S) g
    ((still_asTruth v).bind (Q := fun b => ∃ x, truthOf v = some x ∧ b = (x == isOr)) fun x e => .pure ⟨x, e,
    rfl⟩) fun a _ e => ⟨rfl, e, rfl, rfl⟩).bind
      fun d d' s' S' _ ⟨e, ⟨x, tr, d'⟩, e₁, e₂⟩ => ?_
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
    refine Sim.bindLeft ((ownDropAll sc k n)) fun _ st f₁ => ?_
    refine Sim.bindLeft ((ownDropAll (s := { s₁ with store := st }) f₁.scope k' n)) fun _ st' f₂ => ?_
    refine Sim.bindRight det (Sim.bindRight detDropNone (Sim.bindRight detDropNone ?_))
    have f' := f₁.trans f₂
    refine .pure (f'.good g₁ rfl rfl) ⟨rfl, f, ?_⟩
    rcases way with ⟨-, rfl⟩ | ⟨_, _, -, -, j⟩
    · exact f'.moves
    · exact f'.moves.joinLeft j
  · have no : (x == isOr) = false := by simpa using yes
    rw [d', no]
    simp only [Bool.false_eq_true, ite_false]
    rcases way with ⟨tr', -⟩ | ⟨g₂, other, k, acc, j⟩
    · rw [tr] at tr'; cases tr'; exact absurd rfl yes
    · refine Sim.bindLeft ownRid fun _ st eq => ?_
      rw [eq]
      refine Sim.bindRight detRid ?_
      refine Sim.bindLeft ((ownDropAll sc k n)) fun _ st f₁ => ?_
      refine Sim.bindRight detDropNone ?_
      refine (E false false acc (f₁.good g₁ rfl rfl) f₁.scope).weaken fun a b s₂ S₂ _ ⟨e, f, m⟩ => ?_
      exact ⟨e, f, (f₁.moves.trans m).joinRight j⟩

theorem copiedTest_none {prog : Program} [NoCopies prog] {a : Expr} (plain : ∀ f args, a = .call f args → calleeMethod f = none) :
    copiedTest prog a = none := by
  have : boolTest a = none := by
    unfold boolTest
    split
    · rename_i f e; rw [plain _ _ rfl]
    · rfl
  rw [copiedTest, this]; rfl

omit [NoCopies q] in
/-- What `and` and `or` need of the check. -/
theorem logic_acc {op : BinOp} {a b : Expr} {pre post : List Place} (acc : logic q h op a b pre post = some h') :
    ∃ g l g₀ decided, operand q h a = some (g, l) ∧ afterLoad l g = some g₀ ∧ drops (post ++ pre) g₀ = some decided ∧ tempsIn b = [] ∧
      bareEnds a = false ∧
      ((∃ w, literal a = some w ∧ truthOf w = some (op == .or)) ∧ h' = decided ∨
        ∃ g₁ other, drops pre g₀ = some g₁ ∧ expr q g₁ b = some other ∧ joined decided other = some h') := by
  rw [logic] at acc
  split at acc
  · cases acc
  rename_i ends
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
  obtain ⟨⟨g, l⟩, ka, g₀, kl, decided, kd, acc⟩ := acc
  rw [loads_cons] at kl
  simp only [Option.bind_eq_some_iff] at kl
  obtain ⟨g₀', kl, k⟩ := kl
  cases k
  split at acc
  · cases acc
  · rename_i temps
    refine ⟨g, l, g₀, decided, ka, kl, kd, by simpa using temps, by simpa using ends, ?_⟩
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
theorem logicStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m) (Rs : ∀ m < n, ResultOk q m) : LogicOk q (n + 1) := by
  intro env h h' op a b pre post s S t T con acc g sc
  refine Sim.succ ?_
  obtain ⟨gₐ, l, g₀, decided, ka, kl, kd, temps, whole, way⟩ := logic_acc acc
  have run (plain : ∀ f args, a = .call f args → calleeMethod f = none) :=
    logicWith_eq (prog := q) (operand := evalOperand q n env) (force := loadOperand q n env)
      (getter := loadGetter q n env) (call := (callFun q n · ·)) (destroy := destroy q n) (drop := dropAll q n env)
      (eval := evalExpr q n env) (isOr := op == .or) (b := b) (pre := pre) (post := post) (copiedTest_none plain) (.inr temps)
  have run' (plain : ∀ f args, stripExpr a = .call f args → calleeMethod f = none) := Classical.skolem.mp fun N =>
    logicWith_eq (prog := stripProgram q) (operand := evalOperand (stripProgram q) N env)
      (force := loadOperand (stripProgram q) N env) (getter := loadGetter (stripProgram q) N env) (call := (callFun (stripProgram q) N · ·))
      (destroy := destroy (stripProgram q) N) (drop := dropAll (stripProgram q) N env)
      (eval := evalExpr (stripProgram q) N env) (isOr := op == .or) (b := stripExpr b) (pre := []) (post := []) (copiedTest_none plain)
      (.inl rfl)
  simp only [evalLogic]
  refine .leftNested 2 (.rightNested 2 ?_)
  cases operand_cases ka with
  | @place p x is =>
    -- Both runs read the place.
    obtain ⟨rest, eq, -, -, loc⟩ := run (by simp)
    obtain ⟨rest', right⟩ := run' (by simp [stripExpr])
    rw [eq]
    simp only [fun N => (right N).1]
    simp only [afterLoad, Late.load, Option.bind_eq_bind, Option.bind_eq_some_iff, Ended.drops, List.foldlM_nil, Option.pure_def,
      Option.some.injEq] at kl
    obtain ⟨g₂, k, rfl⟩ := kl
    obtain ⟨rfl, k⟩ := reads_some k
    obtain ⟨is, k⟩ := is.seen k
    rw [stripExpr]
    refine Sim.bind (Q := fun o O s' S' => ∃ r w, o = .loc r ∧ O = .loc r ∧ Has s'.store r w ∧ Has S'.store r w ∧ Flat w ∧
      Moves h g₂ env s.store S.store s'.store S'.store) ?_ fun o O s₁ S₁ g₁ ⟨r, w, e, e', has, has', f, m⟩ => ?_
    · refine Sim.succ ?_
      cases n with
      | zero => exact .fuel
      | succ n =>
      simp only [evalOperand_place]
      refine Sim.nested 1 1 ((simSight (fun m hm => E m (by omega)) is k g sc).bind fun a A s' S' g ⟨b, r, w, _, _, e, e', has, has', f, m⟩ => ?_)
      subst e e'
      exact .pure g ⟨r, w, rfl, rfl, has, has', f, m⟩
    subst e e'
    obtain ⟨r₁, e, e₁⟩ := loc r
    obtain ⟨r₂, right⟩ := Classical.skolem.mp fun N => (right N).2.2.2 r
    rw [e]
    simp only [fun N => (right N).1]
    refine Sim.bindLeft (has.read f true).own fun w' st ⟨eq₁, eq₂⟩ => ?_
    refine Sim.bindRight (has'.read f true).det ?_
    rw [eq₂, eq₁, e₁ w f]
    simp only [fun N => (right N).2 w f]
    refine (settleSim (E n (Nat.le_refl _)) kd f (has.read f true).own
      (has'.read f true).det (.pure rfl) .pure ?_ g₁ g₁ m.scope).weaken fun a b s' S' _ ⟨e, f, m'⟩ => ⟨e, f, m.trans m'⟩
    rcases way with ⟨⟨w, lw, tw⟩, e⟩ | way
    · cases lw
    · exact .inr way
  | last => simp [bareEnds, stripExpr] at whole
  | ends => simp [bareEnds, stripExpr] at whole
  | @value _ a' ea is plain₀ strip shape =>
    -- Both runs have the value.
    cases kl
    have plain : (∀ f args, a = .call f args → calleeMethod f = none) ∧ ∀ f args, stripExpr a = .call f args → calleeMethod f = none := by
      constructor
      · intro f args e
        rcases shape with rfl | ⟨_, _, _, rfl⟩
        · exact (plain₀ f args e).1
        · cases e
      · intro f args e
        rw [strip] at e
        cases is with
        | call _ => rw [stripExpr] at e; cases e; exact (plain₀ _ _ rfl).1
        | _ => simp [stripExpr] at e
    obtain ⟨rest, eq, val, box, -⟩ := run plain.1
    obtain ⟨rest', right⟩ := run' plain.2
    rw [eq]
    simp only [fun N => (right N).1]
    have lit : Gets (evalOperand q n env a) fun o => ∀ w, literal a = some w → o = .val w := by
      cases e : literal a with
      | none => exact fun _ _ _ _ _ h => by cases h
      | some w =>
        obtain ⟨_, ea⟩ := operand_expr ka e
        exact fun m o m' r w' e' => by cases e'; exact (literal_result e (literal_gets q env e ea).2 n).2 m o m' r
    cases n with
    | zero => exact fun _ => ⟨0, .fuel⟩
    | succ n =>
    refine ((Sim.succ (y := fun N => evalOperand (stripProgram q) N env (stripExpr a)) (valueOperand (Rs n (Nat.lt_succ_self n)) ea is plain₀ strip shape g sc)).gets lit).bind
      fun o O s₁ S₁ g₁ ⟨⟨w, f, e, e', m⟩, lit⟩ => ?_
    subst e e'
    have way : truthOf w = some (op == .or) ∧ h' = decided ∨ ∃ g₁ other, drops pre gₐ = some g₁ ∧ expr q g₁ b = some other ∧
        joined decided other = some h' := by
      rcases way with ⟨⟨w', lw, tw⟩, e⟩ | way
      · cases lit w' lw; exact .inl ⟨tw, e⟩
      · exact .inr way
    by_cases boxed : ∃ es c, w = .list es c
    · obtain ⟨es, c, rfl⟩ := boxed
      rw [box]
      simp only [fun N => (right N).2.2.1 es c]
      refine Sim.bindLeft (detAlloc _).own fun r st ⟨e, e'⟩ => ?_
      refine Sim.bindRight (detAlloc _).det ?_
      rw [e', e]
      refine ((settleSim (s₁ := s₁.spare) (S₁ := S₁.spare) (E (n + 1) (Nat.le_refl _)) kd f (detTakeSpare f).own
        (detTakeSpare f).det ?_ ?_ way (g₁.push (fun _ => f.plain) fun _ => f.plain) g₁.spare
        (spare_moves g₁ m.scope).scope)).weaken fun a b s' S' _ ⟨e, f, m'⟩ =>
          ⟨e, f, (m.trans (spare_moves g₁ m.scope)).trans m'⟩
      · refine (detTakeSpare f).own.and fun w st ⟨e, e'⟩ => ?_
        subst e
        rw [e']
        exact f.ownDestroy q (n + 1)
      · exact (detTakeSpare f).det.bind (f.detDestroy _)
    · have boxed : ∀ es c, w ≠ .list es c := fun es c e => boxed ⟨es, c, e⟩
      rw [val w f boxed]
      simp only [fun N => (right N).2.1 w f boxed]
      exact ((settleSim (E (n + 1) (Nat.le_refl _)) kd f (.pure ⟨rfl, rfl⟩) .pure (.pure rfl) .pure way g₁ g₁
        m.scope)).weaken fun a b s' S' _ ⟨e, f, m'⟩ => ⟨e, f, m.trans m'⟩

end MojoGrimoire.Soundness.Ended
