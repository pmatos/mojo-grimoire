import MojoGrimoire.Soundness.ScalarDeclCheck

/-!
Checking the declaration of a list local, `var xs: List[u] = [e₁, …, eₙ]`
or `List[u]()`, with `u` an `Int` or a `Bool` and elements that are
expressions of the fragment. The literal is checked as the initializer of
the list: each element as an owned argument of the type `u`, then each
place it reads again once every element is evaluated. Success types every
element at `u`, and the declaration adds the list, initialized, to the
variables.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck

/-- An expression of the scalar fragment is no literal. -/
theorem literalPlaceLocs_of_opExpr {prog : Program} {P : List (Name × Ty)} {e : Expr}
    (h : opExpr prog P e = true) : literalPlaceLocs e = [] := by
  cases e <;> simp [opExpr, literalPlaceLocs] at h ⊢

/-- A literal of scalar elements has no literal among them, so appending
the places its elements read once they are built changes nothing. -/
theorem literalElemLocs_scalar {prog : Program} {P : List (Name × Ty)} {es : List Expr}
    (exprs : ∀ e ∈ es, opExpr prog P e = true) :
    ∀ ls : List (List Place × Nat), literalElemLocs es ls = ls
  | [] => by cases es <;> rfl
  | (ps, k) :: ls => by
    cases es with
    | nil => rfl
    | cons e es =>
      have tail := literalElemLocs_scalar (es := es)
        (fun x mem => exprs x (List.mem_cons_of_mem _ mem)) ls
      have head := exprs e List.mem_cons_self
      cases e with
      | list _ xs => simp [opExpr] at head
      | int _ | bool _ | place _ | call _ _ | method _ _ _ | unary _ _ | binary _ _ _ =>
        simp [literalElemLocs, tail]
      | str _ | transfer _ | copy _ | listInit _ _ | withDrops _ _ _ _ | temp _ _ | funRef _
      | callValue _ _ _ =>
        simp [opExpr] at head

/-- Checking a list literal of scalar elements of the type `List[u]`, as a
value, reads the state and types each element at `u` and the literal at
its type. -/
theorem checkedListLiteral {prog : Program} {s : Check.State} {u : Ty} {es : List Expr} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L R P s.vars)
    (elem : u = .int ∨ u = .bool) (exprs : ∀ e ∈ es, opExpr prog P e = true)
    (avoid : ∀ e ∈ es, opListUses prog L R e = true) (asRef : Bool := false) :
    CheckReads (checkExprAs prog asRef (.list (.list u) es)) s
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
  rw [literalElemLocs_scalar (P := P) exprs ls]
  apply CheckReads.bind (ScalarCheck.recheckLocsReads prog s ls)
  intro _ _
  simp only [finishGetterLoads, ScalarCheck.scalarGettersCleanup prog
    (opActuals_of_args ((opArgs_eq_all prog P es).trans (List.all_eq_true.mpr fields)) []), Bool.false_eq_true, ite_false]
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

theorem list_visible (prog : Program) {u : Ty} (elem : u = .int ∨ u = .bool) :
    rejectTypeName prog (.list u) = pure () := by
  rcases elem with rfl | rfl <;> rfl

theorem list_declarable (prog : Program) {u : Ty} (elem : u = .int ∨ u = .bool) :
    declarableTy prog (.list u) = true := by
  rcases elem with rfl | rfl <;> rfl

/-- A list literal of scalar elements initializes a `List[u]`, whether its
value is checked as a value or by reference: the check reads the state
and types each element at `u`. -/
theorem checkedListInitValue {prog : Program} {s : Check.State} {u : Ty} {es : List Expr} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L R P s.vars)
    (elem : u = .int ∨ u = .bool) (exprs : ∀ e ∈ es, opExpr prog P e = true)
    (avoid : ∀ e ∈ es, opListUses prog L R e = true) (asRef : Bool) :
    CheckReads (checkInitValue prog (.list u) (.list (.list u) es) (checkExprAs prog asRef (.list (.list u) es))) s
      (fun _ => ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) := by
  unfold checkInitValue
  simp only [wrongIntLiteral]
  apply CheckReads.typedFirst
  have retry := ScalarCheck.resultCopyRetry (e := .list (.list u) es)
    (Q := fun t => t = .list u ∧ ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) .call (.list u)
    (fun r => if r = true then checkExprAs prog true (.list (.list u) es)
      else checkExprAs prog asRef (.list (.list u) es)) (pure true)
    (checkedListLiteral mode fragment noTemps locals elem exprs avoid asRef) fun _ _ => fnConverts_list _ _
  exact CheckReads.copyLast (retry.weaken fun _ h => h.2)

/-- A successful list declaration extends exactly the old checker state,
but for the changes its literal records, and its literal's elements have
typing derivations at the element type. -/
theorem checkedListDecl {prog : Program} {sig : FunDecl} {s s' : Check.State}
    {x : Name} {u : Ty} {es : List Expr} {L R : List Name} {P : List (Name × Ty)}
    (named : x ≠ "_") (mode : ScalarMode s) (fragment : OpFunctions prog)
    (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L R P s.vars)
    (elem : u = .int ∨ u = .bool) (exprs : ∀ e ∈ es, opExpr prog P e = true)
    (avoid : ∀ e ∈ es, opListUses prog L R e = true)
    (ok : (checkSimple prog sig (.decl x (.list u) (some (.list (.list u) es)))).run s = .ok ((), s')) :
    (∀ v ∈ s.vars, v.name ≠ x) ∧ (∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) ∧
    s' = {s with vars := scalarLocal x (.list u) true :: s.vars, changes := s'.changes} := by
  obtain ⟨fresh, typed, state⟩ := checkedDecl
    (Q := fun _ => ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) named (list_visible prog elem)
    (list_declarable prog elem) (by
      rintro _ ⟨⟩
      exact checkedListInitValue mode fragment noTemps locals elem exprs avoid false) ok
  exact ⟨fresh, typed _ rfl, state⟩

end MojoGrimoire.Soundness
