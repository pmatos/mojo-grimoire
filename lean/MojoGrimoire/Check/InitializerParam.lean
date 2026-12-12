import MojoGrimoire.Check.InitializerAssign

/-!
A whole assignment to a mutable parameter that still has its entry
record leaves the same record in place. In particular, the assignment
cannot affect a receiver under construction in the same frame.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core TypeCleanup CallInput

/-- Assigning a whole value to an initialized mutable parameter records
the change and restores the parameter's exact state. The value check
may itself record changes. -/
theorem checkSimple_mutableParam {prog : Program} {fd : FunDecl} {s s' : State}
    {p : Param} {e : Expr} {P : Prop}
    (found : s.vars.find? (·.name == p.name) = some (paramState p)) (mutableParam : p.conv = .mutable)
    (origins : RefFacts.VarOrigins s.vars)
    (mode : checkExprAs prog false e false (some (.var p.name)) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (value : ∀ mid, (typedFirst (valueOwn prog e) <| copyLast do
      let t ← tryCatch (checkExpr prog e) fun err => do
        if err matches .implicitCopy _ && e matches .call .. | .method .. then
          expect (← placeTy prog (.var p.name)) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
        throw err
      expect (← placeTy prog (.var p.name)) t).run s = .ok ((), mid) →
        mid = {s with changes := mid.changes} ∧ P)
    (ok : (checkSimple prog fd (.assign (.var p.name) e)).run s = .ok ((), s')) :
    P ∧ s' = {s with vars := setVar.go (paramState p) s.vars, changes := s'.changes} := by
  change (checkAssign prog (.var p.name) e).run s = _ at ok
  rw [checkAssign_eq] at ok
  have declared (body : CheckM Unit) (run : (if declarationTarget prog p.name then do
      if (← findVar p.name).isNone then rejectDeclaration prog p.name e
      body
    else body).run s = .ok ((), s')) : body.run s = .ok ((), s') := by
    split at run
    · have find : (findVar p.name).run s = .ok (some (paramState p), s) := by rw [findVar_run, found]
      rw [bind_value find] at run
      exact run
    · exact run
  simp only [rejectSubscriptTarget_var, rejectSetterOnly, valueSubscript, mode, rejectBinarySelf_var,
    checkIndices_var, throughGetter, noList, wrong, Option.isSome_none, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, pure_bind] at ok
  have run := declared _ ok
  clear ok
  have marked : mark.run s = .ok (s.changes.length, s) := rfl
  have getState : (get : CheckM State).run s = .ok (s, s) := rfl
  rw [bind_value marked, bind_value getState, bind_value (placeTy_found found)] at run
  obtain ⟨⟨⟩, before, writable, rest⟩ := bind_success run
  have same : before = s := Untouched.requireMutable_readonly _ _ _ _ _ writable
  subst before
  obtain ⟨⟨⟩, mid, read, rest⟩ := bind_success rest
  obtain ⟨midEq, post⟩ := value mid read
  obtain ⟨⟨⟩, built, constructed, rest⟩ := bind_success rest
  have same : built = mid := Untouched.checkConstructed_readonly _ _ _ _ _ _ constructed
  subst built
  have vars : mid.vars = s.vars := by rw [midEq]
  have access : (paramState p).access = .mutable := by simp [paramState, mutableParam]
  have direct := resolvePlace_local (p := .var p.name) found (by simp [access])
  let changed := {mid with changes := mid.changes ++ [(p.name, [])]}
  have change : (changePlace prog (.var p.name)).run mid = .ok ((), changed) :=
    changePlace_known (by rw [vars]; exact direct) (by rw [shapeOf_var]; rfl)
      (RefFacts.invalidatedBy_varOrigins _ _ (by rw [vars]; exact origins))
  have lookup : (lookup p.name).run changed = .ok (paramState p, changed) := by
    rw [lookup_run, show changed.vars = s.vars from vars, found]
  simp only [splitPlace_var] at rest
  rw [bind_value change, bind_value lookup] at rest
  simp only [access, indexed_var, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at rest
  obtain ⟨⟨⟩, last, ended, finish⟩ := bind_success rest
  have same : last = changed := Untouched.checkPartEnd_readonly _ _ _ _ _ _ ended
  subst last
  have update : (setVar (paramState p)).run changed = .ok ((), s') := by
    simp only [paramState, mutableParam] at finish ⊢
    exact finish
  change Except.ok (ε := CheckError) ((), {changed with vars := setVar.go (paramState p) mid.vars}) = _ at update
  cases update
  refine ⟨post, ?_⟩
  change {mid with vars := setVar.go (paramState p) mid.vars, changes := changed.changes} = _
  rw [midEq]

end MojoGrimoire.Check
