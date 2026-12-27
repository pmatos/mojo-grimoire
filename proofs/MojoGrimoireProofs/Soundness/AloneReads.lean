import MojoGrimoireProofs.Check.StmtCases
import MojoGrimoireProofs.Soundness.ScalarCheckExpr

/-!
An assignment to a name that nothing declares checks its value alone before it
rejects the name (`Check.checkAlone`), so that the value's own errors come
first. The check of a value of the fragment only reads the state, so it declares
no variable, and the assignment is still rejected: an accepted assignment names a
variable in scope.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp
open ScalarCheck

/-- Rejecting a member that a type lacks reads the state. -/
theorem lackedMemberReads (prog : Program) (p : Place) (m : Name) (s : Check.State) :
    CheckReads (rejectLackedMember prog p m) s (fun _ => True) := by
  intro c a s' ok
  rw [rejectLackedMember_run] at ok
  split at ok
  · split at ok <;> cases ok
    exact ⟨rfl, trivial⟩
  · cases ok
    exact ⟨rfl, trivial⟩

/-- Typing a variable, or a path of fields from one, reads the state. -/
theorem typeFieldsReads (prog : Program) (s : Check.State) : ∀ {p : Place} {x : Name} {steps : List Step},
    fieldSteps p = some (x, steps) → CheckReads (typePlace prog p) s (fun _ => True)
  | .var x, _, _, _ => by
    rw [typePlace_var]
    exact CheckReads.bind (lookupReads x s) fun _ _ => CheckReads.pure _ trivial
  | .field q f, x, steps, path => by
    obtain ⟨⟨y, inner⟩, path', -⟩ := fieldSteps_field path
    rw [typePlace_field]
    unfold typeField
    exact CheckReads.bind (lackedMemberReads prog q f s) fun _ _ =>
      CheckReads.bind (typeFieldsReads prog s path') fun _ _ =>
        CheckReads.bind (placeTyReads prog s _) fun _ _ => CheckReads.pure _ trivial
  | .index .., _, _, path | .transferred _, _, _, path => by simp [fieldSteps] at path
  | .deref .., _, _, path => by simp [fieldSteps] at path

/-- Typing an element of a list variable, at an index whose own check reads the
state, reads the state. -/
theorem typeElementReads {prog : Program} {s : Check.State} {L R : List Name} {P : List (Name × Ty)}
    {x : Name} {i : Expr} (locals : LocalVars L R P s.vars) (inL : x ∈ L) (notP : P.lookup x = none)
    (list : ∀ t es, i ≠ .list t es) (str : ∀ a, i ≠ .str a) (plain : NotConstruct prog i)
    (index : ∀ k ref, CheckReads (checkExprAs prog ref i) (booked s k) (ScalarTypedAs prog (Strict s) s.vars i)) :
    CheckReads (typePlace prog (.index (.var x) i)) s (fun _ => True) := by
  rw [typePlace_index, typePlace_var]
  apply CheckReads.bind (lackedMemberReads prog _ _ s)
  intro _ _
  cases found : s.vars.find? (·.name == x) with
  | none =>
    intro c a s' ok
    obtain ⟨_, _, look, -⟩ := Check.CallInput.bind_success ok
    obtain ⟨_, _, look, -⟩ := Check.CallInput.bind_success look
    rw [Check.lookup_run] at look
    simp only [found] at look
    cases look
  | some v =>
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨-, u, ty, scalar⟩ := locals.list (List.mem_of_find?_eq_some found) (name ▸ inL) (by rwa [name])
    apply CheckReads.bind (CheckReads.bind (lookupReads x s) fun _ _ => CheckReads.pure (post := fun _ => True) _ trivial)
    intro _ _
    refine CheckReads.bind (P := (· = .list u)) (fun c a s' ok => ?_) ?_
    · rw [placeTy_found (s := {s with changes := c}) found, ty] at ok
      cases ok
      exact ⟨rfl, rfl⟩
    rintro _ rfl
    have fits : checkSubscriptType prog (.list u) i (typeArg prog i) = pure () := rfl
    rw [rejectMissingGetter_list, fits, pure_bind, pure_bind]
    exact CheckReads.bind (CheckReads.slotted false (listIndexReads u list str (fun _ h => typed_fixedIn (.inr plain) h)
        (index ⟨false, s.slotFrom, s.standing, s.owed⟩))) fun _ _ =>
      CheckReads.bind (placeTyReads prog s _) fun _ _ => CheckReads.pure _ trivial

/-- Checking a value of the fragment alone reads the state. -/
theorem aloneReads {prog : Program} {s : Check.State} {e : Expr} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L R P s.vars) (h : opExpr prog P e = true) (avoid : opListUses prog L R e = true) :
    CheckReads (checkAlone prog e) s (fun _ => True) := by
  unfold checkAlone
  split
  · rename_i p
    refine CheckReads.bind (P := fun _ => True) ?_ fun _ _ => CheckReads.pure _ trivial
    cases p with
    | var y => exact typeFieldsReads prog s (p := .var y) rfl
    | field q f =>
      obtain ⟨_, _, _, _, -, path, -⟩ := fieldRead_parts (by simpa [opExpr] using h)
      exact typeFieldsReads prog s path
    | index q i =>
      cases q with
      | var x =>
        simp only [opExpr, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
        simp only [opListUses, Bool.and_eq_true, List.contains_iff_mem] at avoid
        exact typeElementReads locals avoid.1 h.1 (fun t es eq => by subst i; simp [opExpr] at h)
          (fun str eq => by subst i; simp [opExpr] at h) (opExpr_notConstruct h.2)
          (fun k => checkedScalarExpr (s := booked s k) ⟨mode.phase, mode.quiet⟩ fragment noTemps locals h.2 avoid.2)
      | _ => simp [opExpr, fieldRead] at h
    | transferred q => simp [opExpr, fieldRead] at h
    | deref q => simp [opExpr, fieldRead] at h
  · simp [opExpr] at h
  · exact CheckReads.bind (checkedScalarExpr mode fragment noTemps locals h avoid true) fun _ _ => CheckReads.pure _ trivial

/-- What an assignment to `x` checks before the steps that every target has: a
name of a declaration is rejected, and the value comes first for a name that nothing
declares. When a variable of the name is in scope, neither happens. -/
theorem declarationPrefix {prog : Program} {s s' : Check.State} {x : Name} {e : Expr} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) (body : CheckM Unit)
    (ok : (if declarationTarget prog x then do
      if (← findVar x).isNone then rejectDeclaration prog x e
      body
    else do
      if (← findVar x).isNone && !augmentsSelf x e then checkAlone prog e
      body).run s = .ok ((),s')) : body.run s = .ok ((),s') := by
  have find : (findVar x).run s = .ok (some v, s) := by rw [findVar_run, found]
  split at ok <;>
    · rw [bindOk _ find] at ok
      exact ok

/-- The same when no variable of the name is in scope: the steps that follow run once
the value has been read. -/
theorem missingPrefix {prog : Program} {s s' : Check.State} {x : Name} {e : Expr}
    (alone : CheckReads (checkAlone prog e) s (fun _ => True))
    (missing : s.vars.find? (·.name == x) = none) (body : CheckM Unit)
    (ok : (if declarationTarget prog x then do
      if (← findVar x).isNone then rejectDeclaration prog x e
      body
    else do
      if (← findVar x).isNone && !augmentsSelf x e then checkAlone prog e
      body).run s = .ok ((),s')) : ∃ c, body.run {s with changes := c} = .ok ((),s') := by
  have find : (findVar x).run s = .ok (none, s) := by rw [findVar_run, missing]
  split at ok
  · rw [bindOk _ find] at ok
    obtain ⟨_, _, rejected, -⟩ := Check.CallInput.bind_success ok
    exact absurd rejected (rejectDeclaration_fails prog x e s _)
  · rw [bindOk _ find] at ok
    split at ok
    · obtain ⟨_, mid, valued, run⟩ := Check.CallInput.bind_success ok
      rw [(alone s.changes _ mid valued).1] at run
      exact ⟨_, run⟩
    · exact ⟨s.changes, ok⟩

/-- An accepted assignment to `x`, whose value alone reads the state, names a
variable in scope: a name that nothing declares is rejected after its value. -/
theorem assignVar_found {prog : Program} {s out : Check.State} {x : Name} {e : Expr}
    (alone : CheckReads (checkAlone prog e) s (fun _ => True))
    (ok : (checkAssign prog (.var x) e).run s = .ok ((), out)) :
    ∃ v, s.vars.find? (·.name == x) = some v := by
  cases found : s.vars.find? (·.name == x) with
  | some v => exact ⟨v, rfl⟩
  | none =>
    exfalso
    rw [Check.checkAssign_eq] at ok
    have range : rangeIndexBase prog (.var x) = pure none := rfl
    have indices : bareIntElemIndices prog (.var x) = pure (.var x) := rfl
    simp only [Check.rejectSubscriptTarget_var prog x, rejectSetterOnly, valueSubscript, range, indices,
      Check.checkIndices_var, pure_bind] at ok
    obtain ⟨c, run⟩ := missingPrefix alone found _ ok
    have marked : mark.run {s with changes := c} = .ok (c.length, {s with changes := c}) := rfl
    rw [bindOk _ marked, bindOk _ marked] at run
    obtain ⟨v, _, got, _⟩ := Check.CallInput.bind_success run
    rw [Check.lookup_run] at got
    simp only [found] at got
    cases got

end MojoGrimoire.Soundness
