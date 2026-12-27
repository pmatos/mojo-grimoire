import MojoGrimoireProofs.Soundness.Ended.Discards

/-!
A value that the explicit run gives no variable: a copy that is not made, or the result of a call that
nothing reads, which dies as the call ends. The other run stores it.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}
  {α β γ δ : Type}

omit [NoCopies q] in
theorem bare_discard {e : Expr} (k : discard q h e = some h') : Bare (stripExpr e) := by
  unfold discard at k
  split at k
  · rw [stripExpr, stripPlace]; exact .place (.var _)
  · rw [stripExpr, stripExpr, stripPlace]; exact .place (.var _)
  · exact strip_bare k

/-- The value that a statement gives its variable `y`, beside the statement that reads it and the value alone. -/
inductive Unmade (y : Name) : Stmt → Expr → Expr → Prop
  | copy {e : Expr} : e.copied? = none → Unmade y (.discard e) (unmadeOf (.var y) e) e
  | result {e : Expr} : e.copied? = none → Unmade y (.expr e) (unreadOf (.var y) e) e

/-- A value that `T(copy=x)` does not make is read as it is. -/
theorem uncopied_source {e : Expr} (bare : e.copied? = none) : e.copySource = e ∧ e.uncopied = e := by
  have call {f : Name} {x : Expr} (bare : (Expr.call f [x]).copied? = none) : isCopyMaker f = false := by
    cases maker : isCopyMaker f with
    | false => rfl
    | true => simp [Expr.copied?, maker] at bare
  constructor
  · fun_induction Expr.copySource e with
    | case1 e pre early post ih => rw [Expr.copied?] at bare; rw [ih bare]
    | case2 f x maker => simp [call bare] at maker
    | case3 => rfl
    | case4 => rfl
  · unfold Expr.uncopied
    split
    · rw [Expr.copied?] at bare; simp [call bare]
    · simp [call bare]
    · rfl

theorem Unmade.is {y : Name} {r : Stmt} {a e : Expr} (u : Unmade y r a e) : a.unmade? (.var y) = some r := by
  cases u with
  | copy bare => simp [Expr.unmade?, unmadeOf, Place.samePath, uncopied_source bare]
  | result bare => simp [Expr.unmade?, unreadOf, Place.samePath, uncopied_source bare, bare]

theorem Unmade.strip {y : Name} {r : Stmt} {a e : Expr} (u : Unmade y r a e) : stripExpr a = stripExpr e := by
  cases u <;> exact ends_strip

omit [NoCopies q] in
theorem Unmade.bare {y : Name} {r : Stmt} {a e : Expr} (u : Unmade y r a e) (k : unread q h r = some h') : Bare (stripExpr e) := by
  cases u with
  | copy => exact bare_discard k
  | result =>
    simp only [unread, Option.ite_none_left_eq_some] at k
    exact strip_bare k.2

theorem var_same {p : Place} {y : Name} (k : p.samePath (.var y) = true) : p = .var y := by
  cases p <;> simp_all [Place.samePath]

theorem unmade_shape {st r st₂ : Stmt} {y : Name} (is : st.unmade? = some (.var y, r, st₂))
    (plain : storesCopy st = false) : ∃ a e, Unmade y r a e ∧
    ((∃ ty, st = .decl y ty (some a) ∧ st₂ = .decl y ty none) ∨ (st = .assign (.var y) a ∧ st₂ = .pass) ∨ st = .ret (some a)) := by
  have shape : ∀ {y : Name} {a : Expr} {r : Stmt}, a.unmade? (.var y) = some r → a.copied?.isSome = false → ∃ e, Unmade y r a e := by
    intro y a r is bare
    replace bare : a.copied? = none := by simpa using bare
    unfold Expr.unmade? at is
    split at is <;> first
      | cases is; done
      | (split at is
         · rename_i k
           obtain ⟨rfl, rfl⟩ := (Bool.and_eq_true_iff.mp k).imp var_same var_same
           rw [Expr.copied?] at bare
           cases is
           first
             | (rw [(uncopied_source bare).1]; exact ⟨_, .copy bare⟩)
             | (rw [(uncopied_source bare).2, bare]; exact ⟨_, .result bare⟩)
         · cases is)
  unfold Stmt.unmade? at is
  split at is
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Place.var.injEq] at is
    obtain ⟨r', k, rfl, rfl, rfl⟩ := is
    obtain ⟨e, u⟩ := shape k plain
    exact ⟨_, e, u, .inl ⟨_, rfl, rfl⟩⟩
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at is
    obtain ⟨r', k, rfl, rfl, rfl⟩ := is
    obtain ⟨e, u⟩ := shape k plain
    exact ⟨_, e, u, .inr (.inl ⟨rfl, rfl⟩)⟩
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Place.var.injEq] at is
    obtain ⟨r', k, rfl, rfl, rfl⟩ := is
    obtain ⟨e, u⟩ := shape k plain
    exact ⟨_, e, u, .inr (.inr rfl)⟩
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
theorem leavesBlank {y : Name} {ty : Ty} (dc : declared y ty = true) (no : NoArray ty) (n : Nat) : Leaves t (execBlock q n false env [.decl y ty none]) s
    ((y, ⟨⟨s.store.size, []⟩, true, ty, false, none⟩) :: env) (St.noted { s with store := s.store.push .uninit } s.store.size ty no) := by
  cases n with
  | zero => exact Leaves.fuel
  | succ n =>
    simp only [execBlock]
    refine (Leaves.unwind ?_).bind (ownNil n).leaves
    cases n with
    | zero => exact Leaves.fuel
    | succ n =>
      simp only [declared, Bool.and_eq_true, bne_iff_ne] at dc
      obtain ⟨⟨⟨hx, hy⟩, -⟩, ht⟩ := dc
      have hy : (y == "_") = false := by simpa using hy
      simp only [execStmt, Stmt.unmade?, hy, Bool.false_eq_true, ite_false, declareWith]
      refine Leaves.nested 1 ?_
      cases n with
      | zero => exact Leaves.fuel
      | succ n =>
        have blank : (liftM (blankOf q (n + 1) ty) : EvalM Value) = Pure.pure .uninit := by
          simp only [Bool.or_eq_true, beq_iff_eq] at ht
          rcases ht with ((rfl | rfl) | rfl) | rfl <;> simp only [blankOf, lift_pure]
        rw [blank]
        simp only [pure_bind]
        exact Sure.leaves ((detAllocAs _ no _).bind .pure)

/-- What the explicit run does for a copy that is not made, or a result that nothing reads. -/
theorem unmadeSim {n : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m ∧ ResultOk q m) {y : Name} {r : Stmt} {a e : Expr}
    (u : Unmade y r a e) {st₂ : Stmt} (st' : Bool)
    {f : Nat → Value → EvalM Env} {Q : Post Env Env} {R : RetPost}
    (k : unread q h r = some h') (g : Good s S) (sc : Scope s.store S.store h env)
    (next : ∀ w s' S' n, Good s' S' → Flat w → Moves h h' env s.store S.store s'.store S'.store →
      Sim t T (execBlock q n false env [st₂]) (fun N => f N w) s' S' Q R) :
    Sim t T (execBlock q n false env [r, st₂]) (fun N => evalExpr (stripProgram q) N env (stripExpr e) st' >>= f N) s S Q R := by
  cases n with
  | zero => exact Sim.fuel
  | succ n =>
    simp only [execBlock]
    cases n with
    | zero => exact Sim.bindLeft (P := fun _ _ => False) (Own.unwind Own.fuel) fun _ _ k => k.elim
    | succ n =>
      have before : ∀ m < n, ExprOk q m ∧ LogicOk q m := fun m hm => ⟨(E m (by omega)).1, (E m (by omega)).2.1⟩
      have step : Sim t T (execStmt q (n + 1) false env r) (fun N => evalExpr (stripProgram q) N env (stripExpr e) st') s S
          fun a w s' S' => a = env ∧ Flat w ∧ Moves h h' env s.store S.store s'.store S'.store := by
        cases u with
        | copy => exact discardStep before (E n (by omega)).2.2 st' k g sc
        | result =>
          simp only [unread, Option.ite_none_left_eq_some] at k
          exact unreadStep before (E n (by omega)).2.2 st' (fun p is => k.1 (by rw [is])) k.2 g sc
      refine Sim.bind (Sim.unwindLeft step) fun a w s' S' g' ⟨e, fl, m⟩ => ?_
      subst e
      exact next w s' S' _ g' fl m

theorem unmadeDecl {n : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m ∧ ResultOk q m) {y : Name} {ty : Ty} {r : Stmt} {a e : Expr}
    (u : Unmade y r a e) (dc : declared y ty = true) (k : unread q h r = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.decl y ty (some a))) (fun N => execStmt (stripProgram q)
    (N + 1) false env (.decl y ty (some (stripExpr e)))) s S
      (Left κ (some ((y, slot false ty) :: h')) env s.store S.store) (Back κ s.store S.store) := by
  have dc' := dc
  simp only [declared, Bool.and_eq_true, bne_iff_ne] at dc'
  obtain ⟨⟨⟨hx, hy⟩, -⟩, ht⟩ := dc'
  have hy : (y == "_") = false := by simpa using hy
  have is : (Stmt.decl y ty (some a)).unmade? = some (.var y, r, .decl y ty none) := by simp [Stmt.unmade?, u.is]
  have no : (Stmt.decl y ty (some (stripExpr e))).unmade? = none := by simp [Stmt.unmade?, (u.bare k).unmade]
  simp only [execStmt, is, no, hy, Bool.false_eq_true, ite_false, declareWith, bind_assoc]
  refine Sim.level (unmadeSim E u true k g sc fun w s' S' n g' fl m => ?_)
  have na := declared_noArray ht
  have := Sim.leavesLeft (t := t) (T := T) (R := Back κ s.store S.store) (s := s') (S := S') (f := Pure.pure)
      (Q := Left κ (some ((y, slot false ty) :: h')) env s.store S.store)
    (y := fun N => do let v ← bound (stripProgram q) N (evaluators (stripProgram q) N env) env y (stripExpr e) w
                      let r ← allocAs ty v.narrow
                      Pure.pure ((y, ⟨r, true, ty, false, none⟩) :: env)) (leavesBlank (q := q) (env := env) dc na n) <| by
    simp only [bound_still, pure_bind]
    refine Sim.bindRight (detAllocAs _ na _).det (.pure (g'.push (fun _ => .inl rfl) fun _ => fl.narrow.plain).noted ?_)
    exact declared_left g' m.scope i (m.frame sc i f) hx ty (declared_flat ht) rfl slot_list (fun e => by cases e) ⟨rfl, fl.narrow.plain.other⟩
      (.of m.grown m.grown')
  simpa using this

theorem unmadeAssign {n : Nat} (E : ∀ m ≤ n, ExprOk q m ∧ LogicOk q m ∧ ResultOk q m) {y : Name} {r : Stmt} {a e : Expr}
    (u : Unmade y r a e) (known : (h.full y).isSome = true) (other : assignsSelf (.var y) (stripExpr e) = false) (k : unread q h r = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.assign (.var y) a)) (fun N => execStmt (stripProgram q)
    (N + 1) false env (.assign (.var y) (stripExpr e))) s S
      (Left κ (some (set y false h')) env s.store S.store) (Back κ s.store S.store) := by
  have is : (Stmt.assign (.var y) a).unmade? = some (.var y, r, .pass) := by simp [Stmt.unmade?, u.is]
  have no : (Stmt.assign (.var y) (stripExpr e)).unmade? = none := by simp [Stmt.unmade?, (u.bare k).unmade]
  obtain ⟨c, known⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨b, look, path, al, mem, -, hx⟩ := sc.lookup known
  simp only [execStmt, is, no, assign_eq look al (stripExpr e) other]
  refine Sim.level (unmadeSim E u true k g sc fun w s' S' n g' fl m => ?_)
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

end MojoGrimoire.Soundness.Ended
