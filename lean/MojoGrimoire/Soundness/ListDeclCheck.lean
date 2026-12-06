import MojoGrimoire.Soundness.ScalarDeclCheck

/-!
Checking the declaration of a list local, `var xs: List[u] = [e₁, …, eₙ]`
or `List[u]()`, with `u` an `Int` or a `Bool` and scalar elements. The
literal is checked as the initializer of the list: each element as an
owned argument of the type `u`, then each place it reads again once every
element is evaluated. Success types every element at `u`, and the
declaration adds the list, initialized, to the variables.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck

/-- Checking a list literal of scalar elements of the type `List[u]`, as a
value, reads the state and types each element at `u` and the literal at
its type. -/
theorem checkedListLiteral {prog : Program} {s : Check.State} {u : Ty} {es : List Expr} {L : List Name}
    (mode : ScalarMode s) (fragment : ListFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L s.vars) (lenFree : L = [] ∨ findCallee prog "len" = none)
    (elem : u = .int ∨ u = .bool) (scalar : ∀ e ∈ es, scalarExpr e = true)
    (avoid : ∀ e ∈ es, avoids L e = true) :
    CheckReads (checkExprAs prog false (.list (.list u) es)) s
      (fun t => t = .list u ∧ ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) := by
  rw [checkExprAs]
  all_goals try (intros; simp_all; done)
  apply CheckReads.typedFirst
  have literal : CheckReads (literalElem prog (.init (.list u)) (.list u) es.length) s (fun w => w = u) := by
    intro c a s' ok
    rcases elem with rfl | rfl <;> cases ok <;> exact ⟨rfl, rfl⟩
  apply CheckReads.bind literal
  intro w hw
  subst w
  have params : ∀ prm ∈ es.map (fun _ => (⟨.owned, "value", u⟩ : Param)), scalarParam prm = true := by
    intro prm mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rcases elem with rfl | rfl <;> rfl
  have args := ScalarCheck.scalarArguments fragment (.init (.list u)) (typeName (.list u)) .operand
    es.length es.length _ es params scalar fun a mem ref =>
      checkedScalarExpr mode fragment noTemps locals lenFree (scalar a mem) (avoid a mem) ref
  apply CheckReads.bind args
  rintro ls ⟨length, typed, hls, -⟩
  apply CheckReads.bind (scalarRecheckLocs mode locals es scalar avoid ls hls)
  intro _ _
  simp only [finishGetterLoads, ScalarCheck.scalarGettersCleanup prog
    ((scalarArgs_eq_all es).trans (List.all_eq_true.mpr scalar)), Bool.false_eq_true, ite_false]
  refine CheckReads.pure _ ⟨rfl, fun e mem => ?_⟩
  obtain ⟨prm, hp⟩ := exists_zip_of_mem_left
    (ys := es.map fun _ => (⟨.owned, "value", u⟩ : Param)) (by simp) mem
  have hprm := typed e prm hp
  have : prm = ⟨.owned, "value", u⟩ := by
    have := (List.of_mem_zip hp).2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp this
    rfl
  subst this
  exact hprm

/-- A successful list declaration extends exactly the old checker state,
but for the changes its literal records, and its literal's elements have
typing derivations at the element type. -/
theorem checkedListDecl {prog : Program} {sig : FunDecl} {s s' : Check.State}
    {x : Name} {u : Ty} {es : List Expr} {L : List Name}
    (mode : ScalarMode s) (fragment : ListFunctions prog)
    (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L s.vars) (lenFree : L = [] ∨ findCallee prog "len" = none)
    (elem : u = .int ∨ u = .bool) (scalar : ∀ e ∈ es, scalarExpr e = true)
    (avoid : ∀ e ∈ es, avoids L e = true)
    (ok : (checkSimple prog sig (.decl x (.list u) (some (.list (.list u) es)))).run s = .ok ((), s')) :
    (∀ v ∈ s.vars, v.name ≠ x) ∧ (∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) ∧
    s' = {s with vars := scalarLocal x (.list u) true :: s.vars, changes := s'.changes} := by
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  have visible : rejectHidden (.list u) = pure () := by rcases elem with rfl | rfl <;> rfl
  have declarable : declarableTy prog (.list u) = true := by rcases elem with rfl | rfl <;> rfl
  unfold checkSimple at ok
  dsimp only at ok
  obtain ⟨w, mid, input, rest⟩ := bind_ok ok
  unfold checkDeclInput at input
  with_reducible rw [visible] at input
  with_reducible rw [pure_bind] at input
  rw [ScalarCheck.bindOk _ get] at input
  cases present : s.vars.any (·.name == x) with
  | true =>
    simp only [present, ite_true] at input
    obtain ⟨a, mid', dup, _⟩ := bind_ok input
    exact False.elim ((CheckReads.typedFirst (s := s) _ (CheckReads.fail (post := fun _ => False) _))
      s.changes a mid' dup).2
  | false =>
    have fresh : ∀ v ∈ s.vars, v.name ≠ x := fun v mem eq =>
      (List.any_eq_false.mp present v mem) (by simp [eq])
    refine ⟨fresh, ?_⟩
    simp only [present, Bool.false_eq_true, ite_false, declarable, ite_true] at input
    have literal := checkedListLiteral mode fragment noTemps locals lenFree elem scalar avoid
    have value : CheckReads (checkInitValue prog (.list u) (.list (.list u) es)
        (checkExpr prog (.list (.list u) es))) s
        (fun _ => ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) := by
      unfold checkInitValue
      simp only [wrongIntLiteral]
      apply CheckReads.typedFirst
      have retry := ScalarCheck.resultCopyRetry (e := .list (.list u) es)
        (Q := fun t => t = .list u ∧ ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) .call (.list u)
        (fun r => if r = true then checkExprAs prog true (.list (.list u) es)
          else checkExpr prog (.list (.list u) es)) (pure true) literal
      exact CheckReads.copyLast (retry.weaken fun _ h => h.2)
    obtain ⟨state, typed⟩ := value s.changes w mid input
    refine ⟨typed, ?_⟩
    cases rest
    rw [state]
    rfl

end MojoGrimoire.Soundness
