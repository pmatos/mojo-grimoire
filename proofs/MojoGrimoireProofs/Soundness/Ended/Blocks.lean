import MojoGrimoireProofs.Soundness.Ended.Discards

/-!
A copy that the explicit run does not make, and the blocks of both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} {c : Nat} {κ : Ctx}
  {α β γ δ : Type}

/-! # Copies that are not made -/

theorem Bare.unmade {e : Expr} (b : Bare e) (y : Name) : e.unmade? y = none := by cases b <;> rfl

theorem bare_discard {e : Expr} (k : discard q h e = some h') : Bare (stripExpr e) := by
  unfold discard at k
  split at k
  · rw [stripExpr, stripPlace]; exact .var _
  · rw [stripExpr, stripExpr, stripPlace]; exact .var _
  · exact bare k

theorem unmade_shape {st st₂ : Stmt} {y : Name} {e : Expr} (is : st.unmade? = some (y, e, st₂)) :
    (∃ ty, st = .decl y ty (some (unmadeOf y e)) ∧ st₂ = .decl y ty none) ∨ (st = .assign (.var y) (unmadeOf y e) ∧ st₂ = .pass) ∨
      st = .ret (some (unmadeOf y e)) := by
  have shape : ∀ {y : Name} {e e' : Expr}, e.unmade? y = some e' → e = unmadeOf y e' := by
    intro y e e' is
    unfold Expr.unmade? at is
    split at is
    · split at is
      · rename_i k
        simp only [Bool.and_eq_true, beq_iff_eq] at k
        obtain ⟨rfl, rfl⟩ := k
        cases is; rfl
      · cases is
    · cases is
  unfold Stmt.unmade? at is
  split at is
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at is
    obtain ⟨e', k, rfl, rfl, rfl⟩ := is
    exact .inl ⟨_, by rw [shape k], rfl⟩
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at is
    obtain ⟨e', k, rfl, rfl, rfl⟩ := is
    exact .inr (.inl ⟨by rw [shape k], rfl⟩)
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at is
    obtain ⟨e', k, rfl, rfl, rfl⟩ := is
    exact .inr (.inr (by rw [shape k]))
  · cases is

theorem ownNil (n : Nat) : Own t 0 (execBlock q n false env []) s fun e s' => e = env ∧ s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n => simp only [execBlock]; exact .pure ⟨rfl, rfl⟩

theorem ownPass (n : Nat) : Own t 0 (execBlock q n false env [.pass]) s fun e s' => e = env ∧ s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [execBlock]
    have : Own t 0 (execStmt q n false env .pass) s fun e s' => e = env ∧ s' = s := by
      cases n with
      | zero => exact Own.fuel
      | succ n =>
        simp only [execStmt, Stmt.unmade?]
        exact (Own.nested 1 (P := fun e s' => e = env ∧ s' = s) (.pure ⟨rfl, rfl⟩)).weaken (Nat.zero_le _) fun _ _ h => h
    refine this.unwind.and fun e st ⟨e₁, e₂⟩ => ?_
    subst e₁
    cases (congrArg St.store e₂ : st = _)
    exact ownNil n

theorem ownBlank {y : Name} {ty : Ty} (dc : declared y ty = true) (n : Nat) : Own t 0 (execBlock q n false env [.decl y ty none]) s
    fun e s' => e = (y, ⟨⟨s.store.size, []⟩, true, ty, false, none⟩) :: env ∧ s' = { s with store := s.store.push .uninit } := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [execBlock]
    have : Own t 0 (execStmt q n false env (.decl y ty none)) s
        fun e s' => e = (y, ⟨⟨s.store.size, []⟩, true, ty, false, none⟩) :: env ∧ s' = { s with store := s.store.push .uninit } := by
      cases n with
      | zero => exact Own.fuel
      | succ n =>
        simp only [declared, Bool.and_eq_true, bne_iff_ne] at dc
        obtain ⟨⟨⟨hx, hy⟩, -⟩, ht⟩ := dc
        have hy : (y == "_") = false := by simpa using hy
        simp only [execStmt, Stmt.unmade?, hy, Bool.false_eq_true, ite_false, declareWith]
        refine (Own.nested 1 (k := 0) ?_).weaken (Nat.zero_le _) fun _ _ h => h
        cases n with
        | zero => exact Own.fuel
        | succ n =>
          have blank : blankOf q (n + 1) ty = Pure.pure .uninit := by
            simp only [Bool.or_eq_true, beq_iff_eq] at ht
            rcases ht with rfl | rfl <;> simp only [blankOf]
          rw [blank]
          simp only [pure_bind]
          refine (detAlloc _).own.and fun r st ⟨e, e'⟩ => ?_
          subst e
          cases (congrArg St.store e' : st = _)
          exact .pure ⟨rfl, rfl⟩
    refine this.unwind.and fun e st ⟨e₁, e₂⟩ => ?_
    subst e₁
    cases (congrArg St.store e₂ : st = _)
    exact ownNil n

/-- What the explicit run does for a copy that is not made. -/
theorem unmadeSim {n N : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m ∧ ResultOk q m) (hN : 8 * n + 7 ≤ N) {e : Expr}
    {st₂ : Stmt} (st' : Bool)
    {f : Value → EvalM Env} {Q : Post Env Env} {R : RetPost}
    (k : Ended.discard q h e = some h') (g : Good s S) (sc : Scope s.store S.store h env)
    (next : ∀ w s' S' n, Good s' S' → Flat w → Moves h h' env s.store S.store s'.store S'.store → Sim t T 7
    (execBlock q n false env [st₂]) (f w) s' S' Q R) :
    Sim t T 7 (execBlock q n false env [.discard e, st₂]) (evalExpr (stripProgram q) N env (stripExpr e) st' >>= f) s S Q R := by
  cases n with
  | zero => exact fun _ _ _ => .fuel
  | succ n =>
    simp only [execBlock]
    cases n with
    | zero => exact Sim.bindLeft (P := fun _ _ => False) (k := 0) (Own.unwind Own.fuel) fun _ _ k => k.elim
    | succ n =>
      refine Sim.bind (Sim.more (c := 4) (Sim.unwindLeft (discardStep (n := n) (fun m hm => ⟨(E m (by omega)).1, (E m (by omega)).2.1⟩)
        (E n (by omega)).2.2 (by omega) st' k g sc)) (by omega)) fun a w s' S' g' ⟨e, fl, m⟩ => ?_
      subst e
      exact next w s' S' _ g' fl m

theorem unmadeDecl {n N : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m ∧ ResultOk q m) (hN : 8 * n + 7 ≤ N) {y : Name} {ty : Ty} {e : Expr}
    (dc : declared y ty = true) (k : Ended.discard q h e = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T 0 (execStmt q (n + 1) false env (.decl y ty (some (unmadeOf y e)))) (execStmt (stripProgram q)
    (N + 1) false env (.decl y ty (some (stripExpr e)))) s S
      (Left κ (some ((y, false) :: h')) env s.store.size) (Back κ s.store.size) := by
  have dc' := dc
  simp only [declared, Bool.and_eq_true, bne_iff_ne] at dc'
  obtain ⟨⟨⟨hx, hy⟩, -⟩, -⟩ := dc'
  have hy : (y == "_") = false := by simpa using hy
  have is : (Stmt.decl y ty (some (unmadeOf y e))).unmade? = some (y, e, .decl y ty none) := by simp [Stmt.unmade?, Expr.unmade?, unmadeOf]
  have no : (Stmt.decl y ty (some (stripExpr e))).unmade? = none := by simp [Stmt.unmade?, (bare_discard k).unmade]
  rw [execStmt, execStmt]
  simp only [is, no, hy, Bool.false_eq_true, ite_false, declareWith, bind_assoc]
  refine Sim.level (unmadeSim E hN true k g sc fun w s' S' n g' fl m => ?_)
  have := Sim.bindLeft (t := t) (T := T) (c := 7) (R := Back κ s.store.size) (s := s') (S := S') (f := Pure.pure)
      (Q := Left κ (some ((y, false) :: h')) env s.store.size)
    (y := do let v ← movedFrom (stripProgram q) N (evaluators (stripProgram q) N env) (stripExpr e) w
             let r ← alloc v.narrow
             Pure.pure ((y, ⟨r, true, ty, false, none⟩) :: env)) (ownBlank (q := q) (env := env) dc n) fun a st ⟨e₁, e₂⟩ => by
    subst e₁
    cases (congrArg St.store e₂ : st = _)
    rw [fl.movedFrom, pure_bind]
    refine Sim.bindRight (detAlloc _) (by omega) (.pure (g'.push (.inl rfl) fl.narrow.plain) ?_)
    exact declared_left g' m.scope i (m.frame sc i f) hx ty (fun e => by cases e) m.size
  simpa using this

theorem unmadeAssign {n N : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m ∧ ResultOk q m) (hN : 8 * n + 7 ≤ N) {y : Name} {e : Expr}
    (known : (h.lookup y).isSome = true) (k : Ended.discard q h e = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T 0 (execStmt q (n + 1) false env (.assign (.var y) (unmadeOf y e))) (execStmt (stripProgram q)
    (N + 1) false env (.assign (.var y) (stripExpr e))) s S
      (Left κ (some (set y false h')) env s.store.size) (Back κ s.store.size) := by
  have is : (Stmt.assign (.var y) (unmadeOf y e)).unmade? = some (y, e, .pass) := by simp [Stmt.unmade?, Expr.unmade?, unmadeOf]
  have no : (Stmt.assign (.var y) (stripExpr e)).unmade? = none := by simp [Stmt.unmade?, (bare_discard k).unmade]
  obtain ⟨c, known⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨b, look, path, al, mem, -, hx⟩ := sc.lookup known
  rw [execStmt, execStmt]
  simp only [is, no]
  rw [assign_eq look al]
  refine Sim.level (unmadeSim E hN true k g sc fun w s' S' n g' fl m => ?_)
  have := Sim.bindLeft (t := t) (T := T) (c := 7) (R := Back κ s.store.size) (s := s') (S := S') (f := Pure.pure)
      (Q := Left κ (some (set y false h')) env s.store.size)
    (y := do let r ← placeRef (stripProgram q) N env (.var y)
             putIn (stripProgram q) N env (stripExpr e) w r
             Pure.pure env) (ownPass (q := q) (env := env) n) fun a st ⟨e₁, e₂⟩ => by
    rw [e₁]
    cases (congrArg St.store e₂ : st = _)
    refine Sim.bindRight (detPlaceRef look (by omega)) (by omega) ?_
    have cell' := Array.getElem?_eq_getElem (g'.size ▸ m.scope.lt _ mem)
    obtain ⟨St', d, st₂⟩ := detPutIn (T := T) (prog := stripProgram q) (env := env) (n := N) path cell'
        (g'.right _ _ cell') fl (by omega) (stripExpr e)
    refine Sim.bindRight d (by omega) (.pure ⟨g'.output, g'.system, g'.size.trans st₂.size.symm, g'.left,
      st₂.plain fl.narrow.plain g'.right⟩ ?_)
    exact stored_left m.scope i (m.frame sc i f) look hx m.size rfl st₂.size (fun e => by cases e) (fun _ _ => rfl) st₂.rest
  simpa using this

/-! # Blocks -/

/-- What the proof has of a statement that both runs have, or that only the explicit run has. -/
def StmtSim (t T : Thunk (List Name)) (κ : Ctx) (q : Program) (n N : Nat) (env : Env) (st : Stmt) (a : After) (s S : St) : Prop :=
  (∃ st', stripStmt st = [st'] ∧ Sim t T 0 (execStmt q (n + 1) false env st) (execStmt (stripProgram q) (N + 1) false env st') s S
    (Left κ a env s.store.size) (Back κ s.store.size)) ∨
  (stripStmt st = [] ∧ Own t 0 (execStmt q (n + 1) false env st) s fun e s' => e = env ∧ Good s' S ∧ Left κ a env s.store.size env env s' S)

theorem stmtStep {n N : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m ∧ ResultOk q m) (O : OperandOk q n) (B : ∀ m ≤ n, BlockOk q m)
    (hN : 8 * n + 7 ≤ N) {st : Stmt} {a : After} (k : stmt q κ.muts h st = some a)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) : StmtSim t T κ q n N env st a s S := by
  have noTemp : ∀ {x : Name} {ty : Ty}, declared x ty = true → isTempName x = false := by
    intro x ty dc
    simp only [declared, Bool.and_eq_true, bne_iff_ne] at dc
    simpa using dc.1.2
  cases is : st.unmade? with
  | some p =>
    obtain ⟨y, e, st₂⟩ := p
    have k₀ := k
    rw [stmt.eq_def] at k
    simp only [is, Option.bind_eq_some_iff] at k
    obtain ⟨h₁, kd, k⟩ := k
    rcases unmade_shape is with ⟨ty, rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨dc, rfl⟩ := k
      refine .inl ⟨.decl y ty (some (stripExpr e)), ?_, unmadeDecl E hN dc kd g sc i f⟩
      simp [stripStmt, noTemp dc, unmadeOf, stripExpr]
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨known, rfl⟩ := k
      refine .inl ⟨.assign (.var y) (stripExpr e), ?_, unmadeAssign E hN known kd g sc i f⟩
      simp [stripStmt, unmadeOf, stripExpr, stripPlace]
    · cases k
  | none =>
    rw [stmt.eq_def] at k
    simp only [is] at k
    split at k
    · cases k
      refine .inl ⟨.pass, rfl, ?_⟩
      simp only [execStmt, Stmt.unmade?]
      exact Sim.level (.pure g ((Moves.refl sc).ended sc i f))
    · rename_i x ty
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨dc, rfl⟩ := k
      exact .inl ⟨.decl x ty none, by simp [stripStmt, noTemp dc], declareNone (by omega) dc g sc i f⟩
    · rename_i x ty e
      simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at k
      obtain ⟨dc, h₁, k, rfl⟩ := k
      exact .inl ⟨.decl x ty (some (stripExpr e)), by simp [stripStmt, noTemp dc],
        declareStep (E n (Nat.le_refl _)).1 hN is (by simp [Stmt.unmade?, (bare k).unmade]) dc k g sc i f⟩
    · rename_i x e
      simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at k
      obtain ⟨known, h₁, k, rfl⟩ := k
      exact .inl ⟨.assign (.var x) (stripExpr e), by simp [stripStmt, stripPlace],
        assignStep (E n (Nat.le_refl _)).1 hN is (by simp [Stmt.unmade?, (bare k).unmade]) k known g sc i f⟩
    · rename_i f' args
      simp only [Option.map_eq_some_iff] at k
      obtain ⟨h₁, k, rfl⟩ := k
      exact .inl ⟨_, by rw [stripStmt], effectStep (E n (Nat.le_refl _)).2.2 hN (by simp [stripExpr, isCall]) k g sc i f⟩
    · rename_i f' args pre early post
      simp only [Option.map_eq_some_iff] at k
      obtain ⟨h₁, k, rfl⟩ := k
      exact .inl ⟨_, by rw [stripStmt], effectStep (E n (Nat.le_refl _)).2.2 hN (by simp [stripExpr, isCall]) k g sc i f⟩
    · rename_i args
      simp only [Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
      obtain ⟨h₁, ⟨⟨h₂, ls⟩, k, k'⟩, rfl⟩ := k
      exact .inl ⟨_, by rw [stripStmt], printStep O hN k k' g sc i f⟩
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨k, rfl⟩ := k
      exact .inl ⟨.ret none, by simp [stripStmt], retNone k g sc i f⟩
    · rename_i e
      simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨h₁, k, k', rfl⟩ := k
      exact .inl ⟨.ret (some (stripExpr e)), by simp [stripStmt], retSome (fun m hm => (E m hm).1) hN is
        (by simp [Stmt.unmade?, (bare k).unmade]) k k' g sc i f⟩
    · rename_i e a b
      simp only [Option.bind_eq_some_iff] at k
      obtain ⟨h₁, k, x, kx, y, ky, j⟩ := k
      refine .inl ⟨.ifElse (stripExpr e) (stripBlock a) (stripBlock b), ?_, ifStep (E n (Nat.le_refl _)).1 (B n
        (Nat.le_refl _)) hN k kx ky j g sc i f⟩
      have : wayOf e = none := by
        cases e with
        | temp => simp [expr] at k
        | _ => rfl
      rw [stripStmt, this, eraseCopy_none]
    · rename_i e b
      refine .inl ⟨.whileLoop (stripExpr e) (stripBlock b), by rw [stripStmt], whileStep (fun m hm => ⟨(E m hm).1, B m hm⟩) hN ?_ g sc i f⟩
      rw [stmt.eq_def]; simp only [is]; exact k
    · rename_i p
      simp only [Option.map_eq_some_iff] at k
      obtain ⟨h₁, k, rfl⟩ := k
      refine .inr ⟨by rw [stripStmt], ?_⟩
      have := (ownDropStmt (q := q) (t := t) sc k (n + 1)).and (f := Pure.pure) (P' := fun e s' => e = env ∧
          Good s' S ∧ Left κ (some h₁) env s.store.size env env s' S)
        fun e st ⟨e₁, w⟩ => .pure ⟨e₁, w.good g rfl rfl, w.moves.ended sc i f⟩
      simpa using this
    · rename_i x
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨known, rfl⟩ := k
      obtain ⟨c, known⟩ := Option.isSome_iff_exists.mp known
      obtain ⟨b, look, -, -, -, -, hx⟩ := sc.lookup known
      refine .inr ⟨by rw [stripStmt], ?_⟩
      have := (ownDropPresent (q := q) (t := t) sc g.left look hx (n + 1)).and (f := Pure.pure)
        (P' := fun e s' => e = env ∧ Good s' S ∧ Left κ (some (set x false h)) env s.store.size env env s' S) fun e st ⟨e₁, w⟩ => by
          refine .pure ⟨e₁, ⟨g.output, g.system, w.size.trans g.size, ?_, g.right⟩,
            stored_left sc i f look hx (Nat.le_refl _) w.size rfl (fun e => by cases e) w.rest fun _ _ => rfl⟩
          intro l v e
          by_cases is : l = b.ref.loc
          · subst is
            obtain ⟨v', cell⟩ := sc.cell (sc.bound _ _ (mem_of_lookup look) hx).2
            rw [w.gone _ cell] at e
            cases e; exact .inl rfl
          · exact g.left l v (w.rest l is ▸ e)
      simpa using this
    · cases k

theorem Left.trans {a : After} {k k' : Nat} {e e' : Env} {E : Env} {s' S' : St} (ext : ∃ x, e = x ++ env) (l :
    Left κ a e k' e' E s' S') (le : k ≤ k') : Left κ a env k e' E s' S' := by
  obtain ⟨g, e₁, e₂, ⟨x, rfl⟩, sc, i, f, le'⟩ := l
  obtain ⟨y, rfl⟩ := ext
  exact ⟨g, e₁, e₂, ⟨x ++ y, by simp⟩, sc, i, f, Nat.le_trans le le'⟩

/-- A block, from its statements. -/
theorem blockStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m ∧ ResultOk q m ∧ OperandOk q m ∧ BlockOk q m) : BlockOk q (n + 1) := by
  intro N hN κ env h b a s S t T k g sc i f
  cases b with
  | nil =>
    simp only [block, Option.some.injEq] at k
    subst k
    obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    simp only [stripBlock, execBlock]
    exact .pure g ((Moves.refl sc).ended sc i f)
  | cons st rest =>
    simp only [block, Option.bind_eq_some_iff] at k
    obtain ⟨x, ks, k⟩ := k
    simp only [execBlock]
    cases n with
    | zero => exact Sim.bindLeft (P := fun _ _ => False) (k := 0) (Own.unwind Own.fuel) fun _ _ k => k.elim
    | succ n =>
      obtain ⟨N, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
      have step := stmtStep (t := t) (T := T) (N := N) (fun m hm => ⟨(E m (by omega)).1, (E m (by omega)).2.1,
          (E m (by omega)).2.2.1⟩) (E n (by omega)).2.2.2.1
        (fun m hm => (E m (by omega)).2.2.2.2) (by omega) ks g sc i f
      rcases step with ⟨st', strip, sim⟩ | ⟨strip, own⟩
      · rw [stripBlock, strip, List.singleton_append]
        rw [show execBlock (stripProgram q) (N + 2) false env (st' :: stripBlock rest) = (do
          let more ← unwindStep env (destroyOwned (stripProgram q) (N + 1)) (destroy (stripProgram q) (N + 1))
            (dropAll (stripProgram q) (N + 1) env) st' (stripBlock rest)
            (execStmt (stripProgram q) (N + 1) false env st')
          execBlock (stripProgram q) (N + 1) false more (stripBlock rest)) from by rw [execBlock]]
        refine Sim.bind (sim.unwind (R' := Back κ s.store.size) (by omega) fun r r' s' S' g' b => ⟨?_,
          fun a A p P => Purged.back i.owned b p P⟩) fun e e' s' S' g' l => ?_
        · intro p hp o
          obtain ⟨path, lt⟩ := sc.fit p hp o
          exact ⟨path, Nat.lt_of_lt_of_le lt b.1⟩
        · obtain ⟨h₁, rfl, rfl, ext, sc', i', f', le⟩ := l
          exact ((E (n + 1) (Nat.le_refl _)).2.2.2.2 (N := N + 1) (by omega) k g' sc' i' f').mono
            (fun _ _ _ _ _ l => l.trans ext le) fun _ _ _ _ _ b => Back.more b le
      · rw [stripBlock, strip, List.nil_append]
        refine Sim.bindLeft own.unwind fun e st ⟨e₁, g', l⟩ => ?_
        subst e₁
        obtain ⟨h₁, rfl, -, ext, sc', i', f', le⟩ := l
        exact ((E (n + 1) (Nat.le_refl _)).2.2.2.2 (N := N + 2) (by omega) k g' sc' i' f').mono
          (fun _ _ _ _ _ l => l.trans ext le) fun _ _ _ _ _ b => Back.more b le

end MojoGrimoire.Soundness.Ended
