import MojoGrimoireProofs.Soundness.Ended.Stores

/-!
Declarations and assignments in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}

/-- The variables once a variable has another value, or none. -/
theorem stored_left (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) {x : Name} {b : Binding}
    (look : env.lookup x = some b) (hx : x ≠ "$frame") (own : lent b = false) {k K : Array Value} (le : Both κ k K s.store S.store) {a A : Array Value} {c :
    Bool} (loose : Loose a b.ref.loc) (loose' : Loose A b.ref.loc)
    (same : c = true → Same a A b.ref.loc) (rest : ∀ l, l ≠ b.ref.loc → a[l]? = s.store[l]?) (rest' : ∀ l,
    l ≠ b.ref.loc → A[l]? = S.store[l]?) :
    Left κ (some (set x c h)) env k K env env { s with store := a } { S with store := A } := by
  have mem : b.ref.loc ∈ cells env := (sc.bound _ _ (mem_of_lookup look) hx own).2
  have old := sc.loose _ mem
  have g : Grown s.store a := Grown.some (L := (· = b.ref.loc)) (fun l _ ne => rest l ne) fun l e _ => by rw [e]; exact ⟨old.1, loose⟩
  have g' : Grown S.store A := Grown.some (L := (· = b.ref.loc)) (fun l _ ne => rest' l ne) fun l e _ => by rw [e]; exact ⟨old.2, loose'⟩
  refine ⟨_, rfl, rfl, ⟨[], rfl⟩, (sc.set look hx own c g g' same fun l ne hl => ?_).1, i, ?_, le.trans (.of g g')⟩
  · obtain ⟨w, fl, p, p'⟩ := sc.same l hl
    exact ⟨w, fl, (rest l ne).trans p, (rest' l ne).trans p'⟩
  · exact f.next i g g' (fun l _ no => rest l fun e => no (e ▸ mem))
      fun l _ no => rest' l fun e => no (e ▸ mem)

omit [NoCopies prog] in
theorem assign_eq {n : Nat} {x : Name} {b : Binding} (look : env.lookup x = some b) (al : b.alias = false) (e : Expr)
    (no : assignsSelf (.var x) e = false) (value : Expr → EvalM Value) :
    (do if assignsSelf (.var x) e = true then storeSelf prog n (evaluators prog n env) env (.var x)
        else
          assignTo prog env (placeRef prog n env) (evalOperand prog n env) (loadOperand prog n env) (evalExpr prog n env) value
            (loadGetter prog n env) (storeMoved prog n (evaluators prog n env) env (.var x) e) (.var x) e
        Pure.pure env : EvalM Env) = (do
      let v ← value e
      let r ← placeRef prog n env (.var x)
      putIn prog n env (.var x) e v r
      Pure.pure env) := by
  unfold assignTo putIn
  simp only [no, splitPlace, look, Option.any_some, al, Bool.false_eq_true, ite_false, Interp.intElem, fixIndices,
    pure_bind, locatedDrops_self, bind_assoc]

theorem var_eq {p : Place} {x : Name} (e : (p == .var x) = true ∨ (Place.var x == p) = true) : p = .var x := by
  exact e.elim (Place.beq_iff _ _).mp fun e => ((Place.beq_iff _ _).mp e).symm

theorem set_set {x : Name} {a b : Bool} : ∀ {h : Held}, Ended.set x a (Ended.set x b h) = Ended.set x a h
  | [] => rfl
  | (z, d) :: h => by
    simp only [Ended.set]
    split <;> rename_i is <;> simp only [Ended.set, is, ite_true, Bool.false_eq_true, ite_false, set_set]

/-- Ends of one variable leave the rest as it is. -/
theorem self_drops {x : Name} : ∀ {ps : List Place} {h g : Held}, ps.all (· == .var x) = true → drops ps h = some g →
    Ended.set x true g = Ended.set x true h
  | [], _, _, _, k => by cases k; rfl
  | p :: ps, h, g, all, k => by
    simp only [List.all_cons, Bool.and_eq_true] at all
    obtain ⟨is, all⟩ := all
    cases var_eq (.inl is)
    simp only [drops, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Ended.drop, Option.map_eq_some_iff] at k
    obtain ⟨_, ⟨_, r, rfl⟩, k⟩ := k
    obtain ⟨rfl, -⟩ := read_some r
    exact (self_drops all k).trans set_set

omit [NoCopies q] in
/-- `x = x` reads `x`, which holds a value. -/
theorem self_acc {x : Name} {e : Expr} (self : assignsSelf (.var x) e = true) (k : expr q h e = some h') :
    Ended.set x true h' = Ended.set x true h ∧ h.full x = some true := by
  have place {p : Place} (is : assignsSelf (.var x) (.place p) = true) : p = .var x := by
    simp only [assignsSelf, Bool.and_eq_true] at is
    exact var_eq (.inr is.1)
  have ends {a : Expr} {pre early post : List Place} (is : assignsSelf (.var x) (.withDrops a pre early post) = true) :
      pre.all (· == .var x) = true ∧ early = [] ∧ post = [] ∧ assignsSelf (.var x) a = true := by
    unfold assignsSelf at is
    split at is
    · rename_i e
      cases e
      simp only [Bool.and_eq_true] at is
      exact ⟨is.1, rfl, rfl, is.2⟩
    all_goals first | (rename_i e; cases e; done) | cases is
  have around {p : Place} {pre early post : List Place} {g : Held} (is : assignsSelf (.var x) (.withDrops (.place p) pre early post) = true)
      (k : expr q h (.withDrops (.place p) pre early post) = some g) : Ended.set x true g = Ended.set x true h ∧ h.full x = some true := by
    obtain ⟨all, rfl, rfl, self⟩ := ends is
    obtain ⟨y, g₁, g₂, names, full, k₁, -, k₂, -⟩ := place_ends k
    cases place self
    cases names
    cases k₂
    exact ⟨self_drops all k₁, full⟩
  cases shape k with
  | bare b => cases b with
    | place =>
      cases place self
      rw [expr] at k
      obtain ⟨rfl, full⟩ := read_some k
      exact ⟨rfl, full⟩
    | _ => cases self
  | ends b => cases b with
    | place => exact around self k
    | _ => cases (ends self).2.2.2
  | twice is =>
    obtain ⟨g₁, -, k₁, k₂⟩ := place_twice is k
    obtain ⟨all, rfl, rfl, inner⟩ := ends self
    obtain ⟨same, full⟩ := around inner k₁
    rw [List.append_nil, List.append_nil] at k₂
    exact ⟨(self_drops all k₂).trans same, full⟩

omit [NoCopies q] in
/-- What the check says of a value that is assigned: ends around all of it, or none. -/
theorem value_acc {e : Expr} (k : value q h e = some h') : expr q h e = some h' ∨
    ∃ a pre early post g, e = .withDrops (.withDrops a [] [] []) pre early post ∧ expr q h (.withDrops a [] [] []) = some g ∧
      drops (pre ++ early ++ post) g = some h' ∧ (early = [] ∨ post ≠ []) := by
  unfold value at k
  split at k
  · split at k
    · cases k
    rename_i late
    obtain ⟨g, k, k'⟩ := Option.bind_eq_some_iff.mp k
    exact .inr ⟨_, _, _, _, g, rfl, k, k', by simpa [Classical.or_iff_not_imp_left] using late⟩
  · exact .inl k

omit [NoCopies q] in
theorem value_bare {e : Expr} (k : value q h e = some h') : Bare (stripExpr e) := by
  rcases value_acc k with k | ⟨_, _, _, _, _, rfl, k, -⟩
  · exact strip_bare k
  · rw [ends_strip]; exact strip_bare k

omit [NoCopies q] in
theorem value_self {x : Name} {e : Expr} (self : assignsSelf (.var x) e = true) (k : value q h e = some h') :
    Ended.set x true h' = Ended.set x true h ∧ h.full x = some true := by
  rcases value_acc k with k | ⟨a, pre, early, post, g, rfl, k₁, k', -⟩
  · exact self_acc self k
  · unfold assignsSelf at self
    split at self
    · rename_i e
      cases e
      simp only [Bool.and_eq_true] at self
      obtain ⟨same, full⟩ := self_acc self.2 k₁
      rw [List.append_nil, List.append_nil] at k'
      exact ⟨(self_drops self.1 k').trans same, full⟩
    all_goals first | (rename_i e; cases e; done) | cases self

omit [NoCopies q] in
/-- The value that is assigned. -/
theorem valueStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m) {e : Expr} (k : value q h e = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (evalExpr q n env e true) (fun N => evalExpr (stripProgram q) N env (stripExpr e) true) s S (ValQ h h' env s S) := by
  rcases value_acc k with k | ⟨a, pre, early, post, g₁, rfl, inner, k', late⟩
  · exact E n (Nat.le_refl _) true true k g sc
  · rw [ends_strip]
    have outer : explicitBuiltinCopy q env (.withDrops (.withDrops a [] [] []) pre early post) =
        .withDrops (.withDrops a [] [] []) pre early post := by cases a <;> rfl
    match n with
    | 0 => exact Sim.fuel
    | 1 =>
      simp only [evalExpr, outer]
      exact Sim.leftNested 1 Sim.fuel
    | n + 2 =>
      have whole : evalResult q (n + 1) env (.withDrops (.withDrops a [] [] []) pre early post) false true = nested 1 (do
          let v ← evalExpr q n env (.withDrops a [] [] []) true
          dropAll q n env (pre ++ early ++ post)
          Pure.pure (.value v)) := by
        rcases early with _ | ⟨_, _⟩ <;> rcases post with _ | ⟨_, _⟩ <;>
          first | (exfalso; simp at late; done) | (simp only [evalResult, outer, ends_explicit inner]; rfl)
      simp only [evalExpr, outer, whole]
      refine Sim.leftNested 1 (Sim.thenLeft (Q := ResQ h h' env s S) (Sim.leftNested 1 ?_) fun r w s' S' g ⟨e, f, m⟩ => ?_)
      · exact (E n (by omega) true true inner g sc).ends k'
      · subst e
        exact .pure ⟨g, rfl, f, m⟩

/-- The statement `x = x`. -/
theorem selfStep {n : Nat} {x : Name} {e : Expr} (no : (Stmt.assign (.var x) e).unmade? = none)
    (no' : (Stmt.assign (.var x) (stripExpr e)).unmade? = none) (self : assignsSelf (.var x) e = true)
    (self' : assignsSelf (.var x) (stripExpr e) = true) (full : h.full x = some true)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.assign (.var x) e)) (fun N => execStmt (stripProgram q) (N + 1) false env
    (.assign (.var x) (stripExpr e))) s S
      (Left κ (some (set x true h)) env s.store S.store) (Back κ s.store S.store) := by
  simp only [execStmt, no, no', self, self', ite_true]
  refine Sim.level (Sim.noReturn ?_)
  obtain _ | n := n
  · exact Sim.fuel
  refine Sim.succ ?_
  obtain ⟨b, v, at1, cell⟩ := sc.at1 full
  obtain ⟨b', look, path, al, mem, -, hx⟩ := sc.lookup full
  cases look.symm.trans at1.look
  simp only [storeSelf_eq, bind_assoc]
  refine Sim.bindLeft (ownPlaceRef look n) fun r st ⟨e, e'⟩ => ?_
  subst e
  cases (congrArg St.store e' : st = _)
  refine Sim.bindRight (detPlaceRef look) ?_
  refine Sim.bindLeft (ownSelf path cell at1.kept.1 (n + 1) _ _) fun _ st st₁ => ?_
  obtain ⟨St', d, st₂⟩ := detSelf (T := T) (prog := stripProgram q) path at1.cell at1.kept.1
    (· + 1) (fun N => evaluators (stripProgram q) (N + 1) env) (Interp.placeTy (stripProgram q) env (.var x))
  refine Sim.bindRight d (.pure ⟨g.output, g.system, st₁.size.trans (g.size.trans st₂.size.symm),
    st₁.plain (fun _ => at1.kept.1.plain) g.left, st₂.plain (fun _ => at1.kept.1.plain) g.right⟩ ?_)
  exact stored_left sc i f look hx (sc.owns full look) .refl ⟨_, st₁.new, at1.kept.1.plain.other⟩ ⟨_, st₂.new, at1.kept.1.plain.other⟩ (fun _ => ⟨_, at1.kept, st₁.new,
    st₂.new⟩) st₁.rest st₂.rest

/-- The statement `x = e`. -/
theorem assignStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m) {x : Name} {e : Expr} (no : (Stmt.assign (.var x) e).unmade? = none)
    (no' : (Stmt.assign (.var x) (stripExpr e)).unmade? = none) (both : assignsSelf (.var x) e = assignsSelf (.var x) (stripExpr e))
    (k : value q h e = some h')
    (known : (h.full x).isSome = true) (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.assign (.var x) e)) (fun N => execStmt (stripProgram q) (N + 1) false env
    (.assign (.var x) (stripExpr e))) s S
      (Left κ (some (set x true h')) env s.store S.store) (Back κ s.store S.store) := by
  cases self : assignsSelf (.var x) e with
  | true =>
    obtain ⟨same, full⟩ := value_self self k
    rw [same]
    exact selfStep no no' self (both ▸ self) full g sc i f
  | false =>
  have self' := both ▸ self
  simp only [execStmt, no, no']
  refine Sim.level (Sim.noReturn ?_)
  obtain ⟨c, known⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨b, look, path, al, mem, -, hx⟩ := sc.lookup known
  rw [assign_eq look al e self]
  simp only [assign_eq look al (stripExpr e) self']
  refine Sim.bind (valueStep E k g sc) fun v w s' S' g' ⟨e, fl, m⟩ => ?_
  subst e
  refine Sim.bindLeft (ownPlaceRef look n) fun r st ⟨e, e'⟩ => ?_
  subst e
  cases (congrArg St.store e' : st = _)
  refine Sim.bindRight (detPlaceRef look) ?_
  obtain ⟨⟨a, cell, no⟩, A, cell', no'⟩ := m.scope.loose _ mem
  refine Sim.bindLeft (ownPutIn path cell (g'.left _ _ cell no) fl n _ _) fun _ st ⟨v', e, st₁⟩ => ?_
  subst e
  obtain ⟨St', d, st₂⟩ := detPutIn (T := T) (prog := stripProgram q) (env := env) path cell'
      (g'.right _ _ cell' no') fl (.var x) (stripExpr e)
  refine Sim.bindRight d (.pure ⟨g'.output, g'.system, st₁.size.trans (g'.size.trans st₂.size.symm),
    st₁.plain (fun _ => fl.narrow.plain) g'.left, st₂.plain (fun _ => fl.narrow.plain) g'.right⟩ ?_)
  exact stored_left m.scope i (m.frame sc i f) look hx (sc.owns known look) (.of m.grown m.grown') ⟨_, st₁.new, fl.narrow.plain.other⟩
    ⟨_, st₂.new, fl.narrow.plain.other⟩ (fun _ => ⟨_, fl.kept, st₁.new,
    st₂.new⟩) st₁.rest st₂.rest

theorem slot_list {c : Bool} {ty : Ty} (is : (slot c ty).list = true) : ∃ u, ty = .list u := by
  unfold slot at is
  cases ty with
  | list u => exact ⟨u, rfl⟩
  | _ => cases is

/-- No declared variable is memory with a number of places. -/
theorem declared_noArray {ty : Ty} (k : (ty == .int || ty == .bool || ty == .list .int || ty == .list .bool) = true) : NoArray ty := by
  rintro e n rfl
  simp at k

/-- No declared variable is a struct. -/
theorem declared_flat {ty : Ty} (k : (ty == .int || ty == .bool || ty == .list .int || ty == .list .bool) = true) (sn : Name) :
    ty ≠ .struct sn := by
  rintro rfl
  simp at k

theorem declareStep {n : Nat} (E : ExprOk q n) {x : Name} {ty : Ty} {e : Expr} (no :
    (Stmt.decl x ty (some e)).unmade? = none)
    (no' : (Stmt.decl x ty (some (stripExpr e))).unmade? = none) (dc : declared x ty = true) (k : expr q h e = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.decl x ty (some e))) (fun N => execStmt (stripProgram q) (N + 1) false env
    (.decl x ty (some (stripExpr e)))) s S
      (Left κ (some ((x, slot true ty) :: h')) env s.store S.store) (Back κ s.store S.store) := by
  simp only [declared, Bool.and_eq_true, bne_iff_ne] at dc
  obtain ⟨⟨⟨hx, hy⟩, -⟩, ht⟩ := dc
  simp only [execStmt, no, no']
  have hy : (x == "_") = false := by simpa using hy
  simp only [hy, Bool.false_eq_true, ite_false, declareWith, bind_assoc]
  refine Sim.level (Sim.noReturn ?_)
  refine Sim.bind (E true true k g sc) fun v w s' S' g' ⟨e, fl, m⟩ => ?_
  subst e
  simp only [bound_still, pure_bind]
  have na := declared_noArray ht
  refine Sim.sureLeft (detAllocAs _ na _) (Sim.bindRight (detAllocAs _ na _).det (.pure (g'.push (fun _ => fl.narrow.plain) fun _ => fl.narrow.plain).noted ?_))
  exact declared_left g' m.scope i (m.frame sc i f) hx ty (declared_flat ht) rfl slot_list (fun _ => ⟨rfl, fl.kept⟩) ⟨fl.narrow.plain.other, fl.narrow.plain.other⟩
    (.of m.grown m.grown')

omit [NoCopies q] in
/-- A declaration with no value. -/
theorem declareNone {n : Nat} {x : Name} {ty : Ty} (dc : declared x ty = true)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.decl x ty none)) (fun N => execStmt (stripProgram q) (N + 1) false env (.decl x ty none)) s S
      (Left κ (some ((x, slot false ty) :: h)) env s.store S.store) (Back κ s.store S.store) := by
  simp only [declared, Bool.and_eq_true, bne_iff_ne] at dc
  obtain ⟨⟨⟨hx, hy⟩, -⟩, ht⟩ := dc
  have hy : (x == "_") = false := by simpa using hy
  have blank : ∀ prog n, (liftM (blankOf prog (n + 1) ty) : EvalM Value) = Pure.pure .uninit := by
    intro prog n
    simp only [Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with ((rfl | rfl) | rfl) | rfl <;> simp only [blankOf, lift_pure]
  simp only [execStmt, Stmt.unmade?, hy, Bool.false_eq_true, ite_false, declareWith]
  refine Sim.level (Sim.noReturn ?_)
  refine Sim.succ ?_
  cases n with
  | zero => exact Sim.fuel
  | succ n =>
    simp only [blank, pure_bind]
    have na := declared_noArray ht
    refine Sim.sureLeft (detAllocAs _ na _) (Sim.bindRight (detAllocAs _ na _).det (.pure (g.push (fun _ => .inl rfl) fun _ => .inl rfl).noted ?_))
    exact declared_left g sc i f hx ty (declared_flat ht) rfl slot_list (fun e => by cases e) ⟨rfl, rfl⟩ .refl

end MojoGrimoire.Soundness.Ended
