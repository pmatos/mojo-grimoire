import MojoGrimoireProofs.Soundness.Ended.FieldCase
import MojoGrimoireProofs.Soundness.Ended.Unread

/-!
The statements and the blocks of both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}
  {α β γ δ : Type}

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
    obtain ⟨y, r, st₂⟩ := p
    rw [stmt.eq_def] at k
    obtain ⟨y, rfl⟩ : ∃ x, y = .var x := by
      cases y with
      | var x => exact ⟨x, rfl⟩
      | _ => simp [is] at k
    simp only [is, Option.ite_none_left_eq_some, Option.bind_eq_some_iff] at k
    obtain ⟨bare, h₁, kd, k⟩ := k
    obtain ⟨a', e, u, way⟩ := unmade_shape is (Bool.eq_false_iff.mpr bare)
    rcases way with ⟨ty, rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨dc, rfl⟩ := k
      refine .inl ⟨.decl y ty (some (stripExpr e)), ?_, unmadeDecl E u dc kd g sc i f⟩
      simp [stripStmt, noTemp dc, u.strip]
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨known, rfl⟩ := k
      simp only [Bool.and_eq_true, Bool.not_eq_true', u.strip] at known
      refine .inl ⟨.assign (.var y) (stripExpr e), ?_, unmadeAssign E u known.1 known.2 kd g sc i f⟩
      simp [stripStmt, u.strip, stripPlace]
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
        elementStep (fun m hm => (E m hm).1) list.2 is list.1 k g sc i f⟩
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
