import MojoGrimoire.Soundness.ScalarDeclCheck

/-!
Checking the declaration of a list local, `var xs: List[u] = [e₁, …, eₙ]`
or `List[u]()`, with `u` an `Int` or a `Bool` and scalar elements, none
of whose calls runs code of a struct. The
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
theorem checkedListLiteral {prog : Program} {s : Check.State} {u : Ty} {es : List Expr} {L : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L P s.vars)
    (elem : u = .int ∨ u = .bool) (exprs : ∀ e ∈ es, opExpr prog P e = true)
    (avoid : ∀ e ∈ es, opListUses prog L e = true) :
    CheckReads (checkExprAs prog false (.list (.list u) es)) s
      (fun t => t = .list u ∧ ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) := by
  rw [checkExprAs] <;> try (solve | (intros; contradiction))
  apply CheckReads.typedFirst
  have literal : CheckReads (literalElem prog (.init (.list u)) (.list u) es.length) s (fun w => w = u) := by
    intro c a s' ok
    rcases elem with rfl | rfl <;> cases ok <;> exact ⟨rfl, rfl⟩
  apply CheckReads.bind literal
  intro w hw
  subst w
  have params : ∀ prm ∈ es.map (fun _ => (⟨.owned, "value", u⟩ : Param)), ArgParam prog prm := by
    intro prm mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact ArgParam.owned rfl
  have fields : ∀ e ∈ es, opArg prog P e = true := fun e mem => opArg_of_expr (exprs e mem)
  have args := ScalarCheck.scalarArguments fragment locals (.init (.list u)) (typeName (.list u)) .operand
    es.length es.length _ es params fields (NoMutableElement.owned (by
      intro prm mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rfl)) fun a mem ref =>
      checkedScalarExpr mode fragment noTemps locals (exprs a mem) (avoid a mem) ref
  apply CheckReads.bind args
  rintro ls ⟨length, typed, -, -⟩
  apply CheckReads.bind (ScalarCheck.recheckLocsReads prog s ls)
  intro _ _
  simp only [finishGetterLoads, ScalarCheck.scalarGettersCleanup prog
    ((opArgs_eq_all prog P es).trans (List.all_eq_true.mpr fields)), Bool.false_eq_true, ite_false]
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
    {x : Name} {u : Ty} {es : List Expr} {L : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog)
    (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L P s.vars)
    (elem : u = .int ∨ u = .bool) (exprs : ∀ e ∈ es, opExpr prog P e = true)
    (avoid : ∀ e ∈ es, opListUses prog L e = true)
    (ok : (checkSimple prog sig (.decl x (.list u) (some (.list (.list u) es)))).run s = .ok ((), s')) :
    (∀ v ∈ s.vars, v.name ≠ x) ∧ (∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) ∧
    s' = {s with vars := scalarLocal x (.list u) true :: s.vars, changes := s'.changes} := by
  have visible : rejectTypeName prog (.list u) = pure () := by rcases elem with rfl | rfl <;> rfl
  have declarable : declarableTy prog (.list u) = true := by rcases elem with rfl | rfl <;> rfl
  have literal := checkedListLiteral mode fragment noTemps locals elem exprs avoid
  obtain ⟨fresh, typed, state⟩ := checkedDecl
    (Q := fun _ => ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) visible declarable (by
      rintro _ ⟨⟩
      unfold checkInitValue
      simp only [wrongIntLiteral]
      apply CheckReads.typedFirst
      have retry := ScalarCheck.resultCopyRetry (e := .list (.list u) es)
        (Q := fun t => t = .list u ∧ ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) .call (.list u)
        (fun r => if r = true then checkExprAs prog true (.list (.list u) es)
          else checkExpr prog (.list (.list u) es)) (pure true) literal
      exact CheckReads.copyLast (retry.weaken fun _ h => h.2)) ok
  exact ⟨fresh, typed _ rfl, state⟩

end MojoGrimoire.Soundness
