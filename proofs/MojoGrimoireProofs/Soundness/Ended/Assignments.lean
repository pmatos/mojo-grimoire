import MojoGrimoireProofs.Soundness.Ended.Stores

/-!
Declarations and assignments in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}

/-- The variables once a variable has another value, or none. -/
theorem stored_left (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) {x : Name} {b : Binding}
    (look : env.lookup x = some b) (hx : x ≠ "$frame") {k : Nat} (le : k ≤ s.store.size) {a A : Array Value} {c :
    Bool} (size : a.size = s.store.size) (size' : A.size = S.store.size)
    (same : c = true → Same a A b.ref.loc) (rest : ∀ l, l ≠ b.ref.loc → a[l]? = s.store[l]?) (rest' : ∀ l,
    l ≠ b.ref.loc → A[l]? = S.store[l]?) :
    Left κ (some (set x c h)) env k env env { s with store := a } { S with store := A } := by
  have mem : b.ref.loc ∈ cells env := (sc.bound _ _ (mem_of_lookup look) hx).2
  refine ⟨_, rfl, rfl, ⟨[], rfl⟩, (sc.set look hx c size same fun l ne hl => ?_).1, i, ?_, by rw [size]; exact le⟩
  · obtain ⟨w, fl, p, p'⟩ := sc.same l hl
    exact ⟨w, fl, (rest l ne).trans p, (rest' l ne).trans p'⟩
  · exact f.next i (Nat.le_of_eq size.symm) (Nat.le_of_eq size'.symm) (fun l _ no => rest l fun e => no (e ▸ mem))
      fun l _ no => rest' l fun e => no (e ▸ mem)

omit [NoCopies prog] in
theorem assign_eq {n : Nat} {x : Name} {b : Binding} (look : env.lookup x = some b) (al : b.alias = false) (e : Expr)
    (value : Expr → EvalM Value) :
    (do assignTo prog env (placeRef prog n env) (evalOperand prog n env) (loadOperand prog n env) (evalExpr prog n env) value
          (loadGetter prog n env) (fun v r => do
            storeInto (destroy prog n) v r
            if takesValue e then writeRef r (← moved prog n (evaluators prog n env) (← take r))) (.var x) e
        Pure.pure env : EvalM Env) = (do
      let v ← value e
      let r ← placeRef prog n env (.var x)
      putIn prog n env e v r
      Pure.pure env) := by
  unfold assignTo putIn
  simp only [splitPlace, look, Option.any_some, al, Bool.false_eq_true, ite_false, Interp.intElem, fixIndices,
    pure_bind, locatedDrops_self, bind_assoc]

omit [NoCopies q] in
/-- The statement `x = e`. -/
theorem assignStep {n : Nat} (E : ExprOk q n) {x : Name} {e : Expr} (no : (Stmt.assign (.var x) e).unmade? = none)
    (no' : (Stmt.assign (.var x) (stripExpr e)).unmade? = none) (k : expr q h e = some h')
    (known : (h.full x).isSome = true) (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.assign (.var x) e)) (fun N => execStmt (stripProgram q) (N + 1) false env
    (.assign (.var x) (stripExpr e))) s S
      (Left κ (some (set x true h')) env s.store.size) (Back κ s.store.size) := by
  simp only [execStmt, no, no']
  refine Sim.level (Sim.noReturn ?_)
  obtain ⟨c, known⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨b, look, path, al, mem, -, hx⟩ := sc.lookup known
  rw [assign_eq look al]
  simp only [assign_eq look al]
  refine Sim.bind (E true true k g sc) fun v w s' S' g' ⟨e, fl, m⟩ => ?_
  subst e
  refine Sim.bindLeft (ownPlaceRef look n) fun r st ⟨e, e'⟩ => ?_
  subst e
  cases (congrArg St.store e' : st = _)
  refine Sim.bindRight (detPlaceRef look) ?_
  have lt := m.scope.lt _ mem
  have cell := Array.getElem?_eq_getElem lt
  have cell' := Array.getElem?_eq_getElem (g'.size ▸ lt)
  refine Sim.bindLeft (ownPutIn path cell (g'.left _ _ cell) fl n _) fun _ st ⟨v', e, st₁⟩ => ?_
  subst e
  obtain ⟨St', d, st₂⟩ := detPutIn (T := T) (prog := stripProgram q) (env := env) path cell'
      (g'.right _ _ cell') fl (stripExpr e)
  refine Sim.bindRight d (.pure ⟨g'.output, g'.system, st₁.size.trans (g'.size.trans st₂.size.symm),
    st₁.plain fl.narrow.plain g'.left, st₂.plain fl.narrow.plain g'.right⟩ ?_)
  exact stored_left m.scope i (m.frame sc i f) look hx m.size st₁.size st₂.size (fun _ => ⟨_, fl.kept, st₁.new,
    st₂.new⟩) st₁.rest st₂.rest

theorem slot_list {c : Bool} {ty : Ty} (is : (slot c ty).list = true) : ∃ u, ty = .list u := by
  unfold slot at is
  cases ty with
  | list u => exact ⟨u, rfl⟩
  | _ => cases is

omit [NoCopies q] in
theorem declareStep {n : Nat} (E : ExprOk q n) {x : Name} {ty : Ty} {e : Expr} (no :
    (Stmt.decl x ty (some e)).unmade? = none)
    (no' : (Stmt.decl x ty (some (stripExpr e))).unmade? = none) (dc : declared x ty = true) (k : expr q h e = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.decl x ty (some e))) (fun N => execStmt (stripProgram q) (N + 1) false env
    (.decl x ty (some (stripExpr e)))) s S
      (Left κ (some ((x, slot true ty) :: h')) env s.store.size) (Back κ s.store.size) := by
  simp only [declared, Bool.and_eq_true, bne_iff_ne] at dc
  obtain ⟨⟨⟨hx, hy⟩, -⟩, -⟩ := dc
  simp only [execStmt, no, no']
  have hy : (x == "_") = false := by simpa using hy
  simp only [hy, Bool.false_eq_true, ite_false, declareWith, bind_assoc]
  refine Sim.level (Sim.noReturn ?_)
  refine Sim.bind (E true true k g sc) fun v w s' S' g' ⟨e, fl, m⟩ => ?_
  subst e
  simp only [fl.movedFrom, pure_bind]
  refine Sim.bindLeft (detAlloc _).own fun r st ⟨e, e'⟩ => ?_
  subst e
  cases (congrArg St.store e' : st = _)
  refine Sim.bindRight (detAlloc _).det (.pure (g'.push fl.narrow.plain fl.narrow.plain) ?_)
  exact declared_left g' m.scope i (m.frame sc i f) hx ty slot_list (fun _ => ⟨rfl, fl.kept⟩) m.size

omit [NoCopies q] in
/-- A declaration with no value. -/
theorem declareNone {n : Nat} {x : Name} {ty : Ty} (dc : declared x ty = true)
    (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.decl x ty none)) (fun N => execStmt (stripProgram q) (N + 1) false env (.decl x ty none)) s S
      (Left κ (some ((x, slot false ty) :: h)) env s.store.size) (Back κ s.store.size) := by
  simp only [declared, Bool.and_eq_true, bne_iff_ne] at dc
  obtain ⟨⟨⟨hx, hy⟩, -⟩, ht⟩ := dc
  have hy : (x == "_") = false := by simpa using hy
  have blank : ∀ prog n, blankOf prog (n + 1) ty = Pure.pure .uninit := by
    intro prog n
    simp only [Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with ((rfl | rfl) | rfl) | rfl <;> simp only [blankOf]
  simp only [execStmt, Stmt.unmade?, hy, Bool.false_eq_true, ite_false, declareWith]
  refine Sim.level (Sim.noReturn ?_)
  refine Sim.succ ?_
  cases n with
  | zero => exact Sim.fuel
  | succ n =>
    simp only [blank, pure_bind]
    refine Sim.bindLeft (detAlloc _).own fun r st ⟨e, e'⟩ => ?_
    subst e
    cases (congrArg St.store e' : st = _)
    refine Sim.bindRight (detAlloc _).det (.pure (g.push (.inl rfl) (.inl rfl)) ?_)
    exact declared_left g sc i f hx ty slot_list (fun e => by cases e) (Nat.le_refl _)

end MojoGrimoire.Soundness.Ended
