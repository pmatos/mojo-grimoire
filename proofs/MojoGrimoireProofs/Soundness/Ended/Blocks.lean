import MojoGrimoireProofs.Soundness.Ended.FieldCase

/-!
A copy that the explicit run does not make, and the blocks of both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}
  {α β γ δ : Type}

/-! # Copies that are not made -/

theorem Bare.unmade {e : Expr} (b : Bare e) (y : Name) : e.unmade? y = none := by cases b <;> rfl

omit [NoCopies q] in
theorem bare_discard {e : Expr} (k : discard q h e = some h') : Bare (stripExpr e) := by
  unfold discard at k
  split at k
  · rw [stripExpr, stripPlace]; exact .place (.var _)
  · rw [stripExpr, stripExpr, stripPlace]; exact .place (.var _)
  · exact strip_bare k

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

omit [NoCopies q] in
theorem ownNil (n : Nat) : Own t (execBlock q n false env []) s fun e s' => e = env ∧ s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n => simp only [execBlock]; exact .pure ⟨rfl, rfl⟩

omit [NoCopies q] in
theorem ownPass (n : Nat) : Own t (execBlock q n false env [.pass]) s fun e s' => e = env ∧ s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [execBlock]
    have : Own t (execStmt q n false env .pass) s fun e s' => e = env ∧ s' = s := by
      cases n with
      | zero => exact Own.fuel
      | succ n =>
        simp only [execStmt, Stmt.unmade?]
        exact Own.nested 1 (.pure ⟨rfl, rfl⟩)
    refine this.unwind.and fun e st ⟨e₁, e₂⟩ => ?_
    subst e₁
    cases (congrArg St.store e₂ : st = _)
    exact ownNil n

omit [NoCopies q] in
theorem ownBlank {y : Name} {ty : Ty} (dc : declared y ty = true) (n : Nat) : Own t (execBlock q n false env [.decl y ty none]) s
    fun e s' => e = (y, ⟨⟨s.store.size, []⟩, true, ty, false, none⟩) :: env ∧ s' = { s with store := s.store.push .uninit } := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [execBlock]
    have : Own t (execStmt q n false env (.decl y ty none)) s
        fun e s' => e = (y, ⟨⟨s.store.size, []⟩, true, ty, false, none⟩) :: env ∧ s' = { s with store := s.store.push .uninit } := by
      cases n with
      | zero => exact Own.fuel
      | succ n =>
        simp only [declared, Bool.and_eq_true, bne_iff_ne] at dc
        obtain ⟨⟨⟨hx, hy⟩, -⟩, ht⟩ := dc
        have hy : (y == "_") = false := by simpa using hy
        simp only [execStmt, Stmt.unmade?, hy, Bool.false_eq_true, ite_false, declareWith]
        refine Own.nested 1 ?_
        cases n with
        | zero => exact Own.fuel
        | succ n =>
          have blank : blankOf q (n + 1) ty = Pure.pure .uninit := by
            simp only [Bool.or_eq_true, beq_iff_eq] at ht
            rcases ht with ((rfl | rfl) | rfl) | rfl <;> simp only [blankOf]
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
theorem unmadeSim {n : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m ∧ ResultOk q m) {e : Expr}
    {st₂ : Stmt} (st' : Bool)
    {f : Nat → Value → EvalM Env} {Q : Post Env Env} {R : RetPost}
    (k : Ended.discard q h e = some h') (g : Good s S) (sc : Scope s.store S.store h env)
    (next : ∀ w s' S' n, Good s' S' → Flat w → Moves h h' env s.store S.store s'.store S'.store →
      Sim t T (execBlock q n false env [st₂]) (fun N => f N w) s' S' Q R) :
    Sim t T (execBlock q n false env [.discard e, st₂]) (fun N => evalExpr (stripProgram q) N env (stripExpr e) st' >>= f N) s S Q R := by
  cases n with
  | zero => exact Sim.fuel
  | succ n =>
    simp only [execBlock]
    cases n with
    | zero => exact Sim.bindLeft (P := fun _ _ => False) (Own.unwind Own.fuel) fun _ _ k => k.elim
    | succ n =>
      refine Sim.bind (Sim.unwindLeft (discardStep (n := n) (fun m hm => ⟨(E m (by omega)).1, (E m (by omega)).2.1⟩)
        (E n (by omega)).2.2 st' k g sc)) fun a w s' S' g' ⟨e, fl, m⟩ => ?_
      subst e
      exact next w s' S' _ g' fl m

theorem unmadeDecl {n : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m ∧ ResultOk q m) {y : Name} {ty : Ty} {e : Expr}
    (dc : declared y ty = true) (k : Ended.discard q h e = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.decl y ty (some (unmadeOf y e)))) (fun N => execStmt (stripProgram q)
    (N + 1) false env (.decl y ty (some (stripExpr e)))) s S
      (Left κ (some ((y, slot false ty) :: h')) env s.store S.store) (Back κ s.store S.store) := by
  have dc' := dc
  simp only [declared, Bool.and_eq_true, bne_iff_ne] at dc'
  obtain ⟨⟨⟨hx, hy⟩, -⟩, ht⟩ := dc'
  have hy : (y == "_") = false := by simpa using hy
  have is : (Stmt.decl y ty (some (unmadeOf y e))).unmade? = some (y, e, .decl y ty none) := by simp [Stmt.unmade?, Expr.unmade?, unmadeOf]
  have no : (Stmt.decl y ty (some (stripExpr e))).unmade? = none := by simp [Stmt.unmade?, (bare_discard k).unmade]
  simp only [execStmt, is, no, hy, Bool.false_eq_true, ite_false, declareWith, bind_assoc]
  refine Sim.level (unmadeSim E true k g sc fun w s' S' n g' fl m => ?_)
  have := Sim.bindLeft (t := t) (T := T) (R := Back κ s.store S.store) (s := s') (S := S') (f := Pure.pure)
      (Q := Left κ (some ((y, slot false ty) :: h')) env s.store S.store)
    (y := fun N => do let v ← (if isTakenWhole y then Pure.pure else
                        movedFrom (stripProgram q) N (evaluators (stripProgram q) N env) (stripExpr e)) w
                      let r ← alloc v.narrow
                      Pure.pure ((y, ⟨r, true, ty, false, none⟩) :: env)) (ownBlank (q := q) (env := env) dc n) fun a st ⟨e₁, e₂⟩ => by
    subst e₁
    cases (congrArg St.store e₂ : st = _)
    simp only [fl.declared, pure_bind]
    refine Sim.bindRight (detAlloc _).det (.pure (g'.push (fun _ => .inl rfl) fun _ => fl.narrow.plain) ?_)
    exact declared_left g' m.scope i (m.frame sc i f) hx ty (declared_flat ht) rfl slot_list (fun e => by cases e) ⟨rfl, fl.narrow.plain.other⟩
      (.of m.grown m.grown')
  simpa using this

theorem unmadeAssign {n : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m ∧ ResultOk q m) {y : Name} {e : Expr}
    (known : (h.full y).isSome = true) (other : assignsSelf (.var y) (stripExpr e) = false) (k : Ended.discard q h e = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.assign (.var y) (unmadeOf y e))) (fun N => execStmt (stripProgram q)
    (N + 1) false env (.assign (.var y) (stripExpr e))) s S
      (Left κ (some (set y false h')) env s.store S.store) (Back κ s.store S.store) := by
  have is : (Stmt.assign (.var y) (unmadeOf y e)).unmade? = some (y, e, .pass) := by simp [Stmt.unmade?, Expr.unmade?, unmadeOf]
  have no : (Stmt.assign (.var y) (stripExpr e)).unmade? = none := by simp [Stmt.unmade?, (bare_discard k).unmade]
  obtain ⟨c, known⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨b, look, path, al, mem, -, hx⟩ := sc.lookup known
  simp only [execStmt, is, no, assign_eq look al (stripExpr e) other]
  refine Sim.level (unmadeSim E true k g sc fun w s' S' n g' fl m => ?_)
  have := Sim.bindLeft (t := t) (T := T) (R := Back κ s.store S.store) (s := s') (S := S') (f := Pure.pure)
      (Q := Left κ (some (set y false h')) env s.store S.store)
    (y := fun N => do let r ← placeRef (stripProgram q) N env (.var y)
                      putIn (stripProgram q) N env (.var y) (stripExpr e) w r
                      Pure.pure env) (ownPass (q := q) (env := env) n) fun a st ⟨e₁, e₂⟩ => by
    rw [e₁]
    cases (congrArg St.store e₂ : st = _)
    refine Sim.bindRight (detPlaceRef look) ?_
    obtain ⟨⟨a, cell, no⟩, A, cell', no'⟩ := m.scope.loose _ mem
    obtain ⟨St', d, st₂⟩ := detPutIn (T := T) (prog := stripProgram q) (env := env) path cell'
        (g'.right _ _ cell' no') fl (.var y) (stripExpr e)
    refine Sim.bindRight d (.pure ⟨g'.output, g'.system, g'.size.trans st₂.size.symm, g'.left,
      st₂.plain (fun _ => fl.narrow.plain) g'.right⟩ ?_)
    exact stored_left m.scope i (m.frame sc i f) look hx (sc.owns known look) (.of m.grown m.grown') ⟨a, cell, no⟩
      ⟨_, st₂.new, fl.narrow.plain.other⟩ (fun e => by cases e) (fun _ _ => rfl) st₂.rest
  simpa using this

/-! # Blocks -/

/-- What the proof has of a statement that both runs have, or that only the explicit run has. -/
def StmtSim (t T : Thunk (List Name)) (κ : Ctx) (q : Program) (n : Nat) (env : Env) (st : Stmt) (a : After) (s S : St) : Prop :=
  (∃ st', stripStmt st = [st'] ∧ Sim t T (execStmt q (n + 1) false env st) (fun N => execStmt (stripProgram q) (N + 1) false env st') s S
    (Left κ a env s.store S.store) (Back κ s.store S.store)) ∨
  (stripStmt st = [] ∧ Own t (execStmt q (n + 1) false env st) s fun e s' => e = env ∧ Good s' S ∧ Left κ a env s.store S.store env env s' S)

theorem stmtStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m ∧ ResultOk q m) (O : OperandOk q n) (M : ∀ m < n, MadeOk q m) (B : ∀ m ≤ n, BlockOk q m)
    {st : Stmt} {a : After} (k : stmt q κ.exit h st = some a)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) : StmtSim t T κ q n env st a s S := by
  have noTemp : ∀ {x : Name} {ty : Ty}, declared x ty = true → isTempName x = false := by
    intro x ty dc
    simp only [declared, Bool.and_eq_true, bne_iff_ne] at dc
    simpa using dc.1.2
  cases is : st.unmade? with
  | some p =>
    obtain ⟨y, e, st₂⟩ := p
    rw [stmt.eq_def] at k
    simp only [is, Option.bind_eq_some_iff] at k
    obtain ⟨h₁, kd, k⟩ := k
    rcases unmade_shape is with ⟨ty, rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨dc, rfl⟩ := k
      refine .inl ⟨.decl y ty (some (stripExpr e)), ?_, unmadeDecl E dc kd g sc i f⟩
      simp [stripStmt, noTemp dc, unmadeOf, stripExpr]
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨known, rfl⟩ := k
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at known
      refine .inl ⟨.assign (.var y) (stripExpr e), ?_, unmadeAssign E known.1 known.2 kd g sc i f⟩
      simp [stripStmt, unmadeOf, stripExpr, stripPlace]
    · cases k
  | none =>
    have k₀ := k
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
      exact .inl ⟨.decl x ty none, by simp [stripStmt, noTemp dc], declareNone dc g sc i f⟩
    · rename_i x ty e
      simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at k
      obtain ⟨dc, h₁, k, rfl⟩ := k
      exact .inl ⟨.decl x ty (some (stripExpr e)), by simp [stripStmt, noTemp dc],
        declareStep (E n (Nat.le_refl _)).1 is (by simp [Stmt.unmade?, (strip_bare k).unmade]) dc k g sc i f⟩
    · rename_i x e
      simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at k
      obtain ⟨known, h₁, k, rfl⟩ := k
      simp only [Bool.and_eq_true, beq_iff_eq] at known
      exact .inl ⟨.assign (.var x) (stripExpr e), by simp [stripStmt, stripPlace],
        assignStep (fun m hm => (E m hm).1) is (by simp [Stmt.unmade?, (value_bare k).unmade]) known.2 k known.1 g sc i f⟩
    · rename_i x j e
      simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at k
      obtain ⟨list, h₁, k, rfl⟩ := k
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at list
      exact .inl ⟨.assign (.index (.var x) (stripExpr j)) (stripExpr e), by simp [stripStmt, stripPlace],
        elementStep (fun m hm => (E m hm).1) list.2 list.1 k g sc i f⟩
    · rename_i p x e
      obtain ⟨same, sim⟩ := fieldCase (fun m hm => (E m hm).1) M k₀ g sc i f
      exact .inl ⟨.assign (.field p x) (stripExpr e), by simp only [stripStmt, same], sim⟩
    · rename_i x
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨known, rfl⟩ := k
      exact .inl ⟨_, by rw [stripStmt], effectVar known g sc i f⟩
    · rename_i e _
      simp only [Option.map_eq_some_iff] at k
      obtain ⟨h₁, k, rfl⟩ := k
      exact .inl ⟨_, by rw [stripStmt], effectStep (fun m hm => (E m hm).1) (E n (Nat.le_refl _)).2.2 k g sc i f⟩
    · rename_i args
      simp only [Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
      obtain ⟨h₁, ⟨⟨h₂, ls⟩, k, k'⟩, rfl⟩ := k
      exact .inl ⟨_, by rw [stripStmt], printStep O k k' g sc i f⟩
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨k, rfl⟩ := k
      exact .inl ⟨.ret none, by simp [stripStmt], retNone k g sc i f⟩
    · rename_i e
      simp only [Option.ite_none_left_eq_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨-, h₁, k, k', rfl⟩ := k
      exact .inl ⟨.ret (some (stripExpr e)), by simp [stripStmt], retSome (fun m hm => (E m hm).1) is
        (by simp [Stmt.unmade?, (strip_bare k).unmade]) k k' g sc i f⟩
    · rename_i e a b
      simp only [Option.bind_eq_some_iff] at k
      obtain ⟨h₁, k, x, kx, y, ky, j⟩ := k
      refine .inl ⟨.ifElse (stripExpr e) (stripBlock a) (stripBlock b), ?_, ifStep (E n (Nat.le_refl _)).1 (B n
        (Nat.le_refl _)) k kx ky j g sc i f⟩
      have : wayOf e = none := by
        cases e with
        | temp => simp [expr] at k
        | _ => rfl
      rw [stripStmt, this, eraseCopy_none]
    · rename_i e b
      refine .inl ⟨.whileLoop (stripExpr e) (stripBlock b), by rw [stripStmt], whileStep (fun m hm => ⟨(E m hm).1, B m hm⟩) ?_ g sc i f⟩
      rw [stmt.eq_def]; simp only [is]; exact k
    · rename_i p
      simp only [Option.map_eq_some_iff] at k
      obtain ⟨h₁, k, rfl⟩ := k
      refine .inr ⟨by rw [stripStmt], ?_⟩
      have := (ownDropStmt (q := q) (t := t) sc k (n + 1)).and (f := Pure.pure) (P' := fun e s' => e = env ∧
          Good s' S ∧ Left κ (some h₁) env s.store S.store env env s' S)
        fun e st ⟨e₁, w⟩ => .pure ⟨e₁, w.good g rfl rfl, w.moves.ended sc i f⟩
      simpa using this
    · rename_i x
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨known, rfl⟩ := k
      obtain ⟨c, known⟩ := Option.isSome_iff_exists.mp known
      obtain ⟨b, look, -, -, mem, -, hx⟩ := sc.lookup known
      obtain ⟨⟨v₀, cell₀, no₀⟩, loose'⟩ := sc.loose _ mem
      refine .inr ⟨by rw [stripStmt], ?_⟩
      have := (ownDropPresent (q := q) (t := t) sc g.left look hx (sc.owns known look) (n + 1)).and (f := Pure.pure)
        (P' := fun e s' => e = env ∧ Good s' S ∧ Left κ (some (set x false h)) env s.store S.store env env s' S) fun e st ⟨e₁, w⟩ => by
          refine .pure ⟨e₁, ⟨g.output, g.system, w.size.trans g.size, ?_, g.right⟩,
            stored_left sc i f look hx (sc.owns known look) .refl ⟨_, w.gone _ cell₀, rfl⟩ loose' (fun e => by cases e) w.rest fun _ _ => rfl⟩
          intro l v e
          by_cases is : l = b.ref.loc
          · subst is
            rw [w.gone _ cell₀] at e
            cases e; exact fun _ => .inl rfl
          · exact g.left l v (w.rest l is ▸ e)
      simpa using this
    · cases k

theorem Left.trans {a : After} {k K k' K' : Array Value} {e e' : Env} {E : Env} {s' S' : St} (ext : ∃ x, e = x ++ env) (l :
    Left κ a e k' K' e' E s' S') (le : Both κ k K k' K') : Left κ a env k K e' E s' S' := by
  obtain ⟨g, e₁, e₂, ⟨x, rfl⟩, sc, i, f, le'⟩ := l
  obtain ⟨y, rfl⟩ := ext
  exact ⟨g, e₁, e₂, ⟨x ++ y, by simp⟩, sc, i, f, le.trans le'⟩

/-- A block, from its statements. -/
theorem blockStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m ∧ ResultOk q m ∧ OperandOk q m ∧ MadeOk q m ∧ BlockOk q m) : BlockOk q (n + 1) := by
  intro κ env h b a s S t T k g sc i f
  cases b with
  | nil =>
    simp only [block, Option.some.injEq] at k
    subst k
    refine Sim.succ ?_
    simp only [stripBlock, execBlock]
    exact .pure g ((Moves.refl sc).ended sc i f)
  | cons st rest =>
    simp only [block, Option.bind_eq_some_iff] at k
    obtain ⟨x, ks, k⟩ := k
    simp only [execBlock]
    cases n with
    | zero => exact Sim.bindLeft (P := fun _ _ => False) (Own.unwind Own.fuel) fun _ _ k => k.elim
    | succ n =>
      have step := stmtStep (t := t) (T := T) (fun m hm => ⟨(E m (by omega)).1, (E m (by omega)).2.1,
          (E m (by omega)).2.2.1⟩) (E n (by omega)).2.2.2.1
        (fun m hm => (E m (by omega)).2.2.2.2.1) (fun m hm => (E m (by omega)).2.2.2.2.2) ks g sc i f
      rcases step with ⟨st', strip, sim⟩ | ⟨strip, own⟩
      · rw [stripBlock, strip, List.singleton_append]
        refine Sim.succ ?_
        simp only [execBlock]
        refine Sim.bind ((Sim.succ sim).unwind (R' := Back κ s.store S.store) fun r r' s' S' g' b => ⟨?_,
          fun a A p P => Purged.back i.owned b p P⟩) fun e e' s' S' g' l => ?_
        · exact ⟨fit_but sc.fit.1 b.1.1, fit_but sc.fit.2 b.1.2⟩
        · obtain ⟨h₁, rfl, rfl, ext, sc', i', f', le⟩ := l
          exact ((E (n + 1) (Nat.le_refl _)).2.2.2.2.2 k g' sc' i' f').mono
            (fun _ _ _ _ _ l => l.trans ext le) fun _ _ _ _ _ b => Back.more b le
      · rw [stripBlock, strip, List.nil_append]
        refine Sim.bindLeft own.unwind fun e st ⟨e₁, g', l⟩ => ?_
        subst e₁
        obtain ⟨h₁, rfl, -, ext, sc', i', f', le⟩ := l
        exact ((E (n + 1) (Nat.le_refl _)).2.2.2.2.2 k g' sc' i' f').mono
          (fun _ _ _ _ _ l => l.trans ext le) fun _ _ _ _ _ b => Back.more b le

end MojoGrimoire.Soundness.Ended
