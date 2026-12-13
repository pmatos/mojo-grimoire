import MojoGrimoireProofs.Check.InitializerLifetime
import MojoGrimoireProofs.Check.KeepStmt
import MojoGrimoireProofs.Check.ListElementWrite
import MojoGrimoireProofs.Check.RefWrites

/-!
Assignment to a field of a variable, including an initializer's receiver. A direct field path
skips all subscript handling. The successful value check may record
changes, but leaves the receiver in place for the assignment to update.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core TypeCleanup CallInput

/-- A value expression without an assignment target uses ordinary value
mode. Assignment may first need to supply a target for a getter. -/
theorem checkExpr_asValue (prog : Program) (e : Expr) :
    checkExpr prog e = checkExprAs prog false e := rfl

/-- An assignment through no subscript has no setter to select or
indices to recheck when the value reads the same place. -/
theorem unindexedAssignment (prog : Program) (p : Place) (e : Expr)
    (flat : splitPlace.indexed p = false) :
    rejectSetterOnly prog p = pure () ∧ rejectBinarySelf prog p e = pure () := by
  have path : ∀ q : Place, splitPlace.indexed q = false →
      rejectSetterOnly prog q = pure () ∧ plainIndices q = true := by
    intro q
    induction q using splitPlace.indexed.induct <;>
      simp_all [splitPlace.indexed, rejectSetterOnly, plainIndices]
  obtain ⟨setter, plain⟩ := path p flat
  refine ⟨setter, ?_⟩
  unfold rejectBinarySelf
  split
  · simp [plain]
  · rfl

/-- A direct field assignment checks permission on the starting
variable. It keeps its identity and access and initializes exactly
the assigned path. The property of the value check is passed on. -/
theorem checkSimple_directField {prog : Program} {fd : FunDecl} {s s' : State}
    {v : VarState} {q : Place} {f : Name} {e : Expr} {u : Ty} {shape : Shape} {P : Prop}
    (found : s.vars.find? (·.name == (splitPlace (.field q f)).1) = some v)
    (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp)
    (flat : splitPlace.indexed (.field q f) = false)
    (indices : checkIndices prog (.field q f) = pure ())
    (getter : throughGetter prog (.field q f) = pure false)
    (typed : (placeTy prog (.field q f)).run s = .ok (u, s))
    (shaped : shapeOf prog (.field q f) = pure shape)
    (origins : RefFacts.VarOrigins s.vars)
    (valueMode : checkExprAs prog false e false (some (.field q f)) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (value : ∀ mid, (typedFirst (valueOwn prog e) <| copyLast do
      let t ← tryCatch (checkExpr prog e) fun err => do
        if err matches .implicitCopy _ && e matches .call .. | .method .. then
          expect (← placeTy prog (.field q f)) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
        throw err
      expect (← placeTy prog (.field q f)) t).run s = .ok ((), mid) →
        mid = {s with changes := mid.changes} ∧ P)
    (ok : (checkSimple prog fd (.assign (.field q f) e)).run s = .ok ((), s')) :
    (requireMutable (.field q f)).run s = .ok ((), s) ∧
    P ∧ s' = {s with vars := setVar.go (receiverAssigned prog v (splitPlace (.field q f)).2) s.vars,
                     changes := s'.changes} := by
  change (checkAssign prog (.field q f) e).run s = _ at ok
  rw [checkAssign_eq] at ok
  obtain ⟨setter, binary⟩ := unindexedAssignment prog _ e flat
  simp only [rejectSubscriptTarget, setter, valueSubscript, valueMode, binary, indices, getter,
    noList, wrong, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind] at ok
  have marked : mark.run s = .ok (s.changes.length, s) := rfl
  have getState : (get : CheckM State).run s = .ok (s, s) := rfl
  rw [bind_value marked, bind_value getState, bind_value typed] at ok
  obtain ⟨⟨⟩, before, writable, rest⟩ := bind_success ok
  have same : before = s := Untouched.requireMutable_readonly _ _ _ _ _ writable
  subst before
  obtain ⟨⟨⟩, mid, read, rest⟩ := bind_success rest
  obtain ⟨midEq, post⟩ := value mid read
  obtain ⟨⟨⟩, built, constructed, rest⟩ := bind_success rest
  have same : built = mid := Untouched.checkConstructed_readonly _ _ _ _ _ _ constructed
  subst built
  have vars : mid.vars = s.vars := by rw [midEq]
  have direct := resolvePlace_local found plain
  let changed := {mid with changes := mid.changes ++ [shape]}
  have change : (changePlace prog (.field q f)).run mid = .ok ((), changed) :=
    changePlace_known (by rw [vars]; exact direct) (by rw [shaped]; rfl)
      (RefFacts.invalidatedBy_varOrigins _ _ (by rw [vars]; exact origins))
  have lookup : (lookup (splitPlace (.field q f)).1).run changed = .ok (v, changed) := by
    rw [lookup_run, show changed.vars = s.vars from vars, found]
  rw [bind_value change, bind_value lookup] at rest
  simp only [flat, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at rest
  obtain ⟨⟨⟩, last, ended, finish⟩ := bind_success rest
  have same : last = changed := Untouched.checkPartEnd_readonly _ _ _ _ _ _ ended
  subst last
  have update {new : VarState} (run : (setVar new).run changed = .ok ((), s')) :
      s' = {s with vars := setVar.go new s.vars, changes := s'.changes} := by
    change Except.ok (ε := CheckError) ((), {changed with vars := setVar.go new mid.vars}) = _ at run
    cases run
    change {mid with vars := setVar.go new mid.vars, changes := changed.changes} = _
    rw [midEq]
  exact ⟨writable, post, update finish⟩

/-- Updating a complete variable at a field leaves a complete value,
still held at the root. The change to its record can affect the paths
of touched fields. The other records are unchanged. -/
theorem directField_records {prog : Program} {vars : List VarState} {v : VarState} {path : Path}
    (found : vars.find? (·.name == v.name) = some v) (full : v.uninit = []) :
    ∃ before after next, vars = before ++ v :: after ∧
      setVar.go (receiverAssigned prog v path) vars = before ++ next :: after ∧
      next.name = v.name ∧ next.ty = v.ty ∧ next.access = v.access ∧
      next.uninit = [] ∧ initialized next.held [] = false := by
  induction vars with
  | nil => simp at found
  | cons u rest ih =>
    by_cases same : u.name = v.name
    · have eq : u = v := by simpa [List.find?, same] using found
      subst u
      refine ⟨[], rest, receiverAssigned prog v path, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
      · simp [setVar.go, receiverAssigned]
      · simp [receiverAssigned, full, initPart]
      · simp only [receiverAssigned, initialized_uninitialize]; simp [initialized]
    · have tail : rest.find? (·.name == v.name) = some v := by
        simpa [List.find?, beq_eq_false_iff_ne.mpr same] using found
      obtain ⟨before, after, next, old, updated, facts⟩ := ih tail
      refine ⟨u :: before, after, next, by rw [old]; rfl, ?_, facts⟩
      rw [setVar.go]
      simp only [show (receiverAssigned prog v path).name = v.name from rfl,
        beq_eq_false_iff_ne.mpr same, Bool.false_eq_true, ite_false, updated, List.cons_append]

/-- A direct variable assignment checks the end of the previous
value at the root and updates its record. This covers both a mutable
parameter and the assignment to `self` on a value return. -/
theorem checkAssign_initializerVar {prog : Program} {s s' : State}
    {x : Name} {v : VarState} {e : Expr} {P : Prop}
    (found : s.vars.find? (·.name == x) = some v)
    (notAlias : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp)
    (origins : RefFacts.VarOrigins s.vars)
    (mode : checkExprAs prog false e false (some (.var x)) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (value : ∀ mid, (typedFirst (valueOwn prog e) <| copyLast do
      let t ← tryCatch (checkExpr prog e) fun err => do
        if err matches .implicitCopy _ && e matches .call .. | .method .. then
          expect (← placeTy prog (.var x)) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
        throw err
      expect (← placeTy prog (.var x)) t).run s = .ok ((), mid) →
        mid = {s with changes := mid.changes} ∧ P)
    (ok : (checkAssign prog (.var x) e).run s = .ok ((), s')) :
    P ∧ s' = {s with vars := setVar.go (receiverAssigned prog v []) s.vars, changes := s'.changes} ∧
      ∃ c t, (checkPartEnd prog v []).run {s with changes := c} = .ok ((), t) := by
  rw [checkAssign_eq] at ok
  have declared (body : CheckM Unit) (run : (if declarationTarget prog x then do
      if (← findVar x).isNone then rejectDeclaration prog x e
      body
    else body).run s = .ok ((), s')) : body.run s = .ok ((), s') := by
    split at run
    · have find : (findVar x).run s = .ok (some v, s) := by rw [findVar_run, found]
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
  have direct := resolvePlace_local (p := .var x) found notAlias
  let changed := {mid with changes := mid.changes ++ [(x, [])]}
  have change : (changePlace prog (.var x)).run mid = .ok ((), changed) :=
    changePlace_known (by rw [vars]; exact direct) (by rw [shapeOf_var]; rfl)
      (RefFacts.invalidatedBy_varOrigins _ _ (by rw [vars]; exact origins))
  have lookup : (lookup x).run changed = .ok (v, changed) := by
    rw [lookup_run, show changed.vars = s.vars from vars, found]
  simp only [splitPlace_var] at rest
  rw [bind_value change, bind_value lookup] at rest
  have plain : (v.access matches .alias ..) = false := by
    cases access : v.access <;> first | rfl | exact absurd access (notAlias _ _ _ _)
  simp only [indexed_var, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at rest
  obtain ⟨⟨⟩, last, ended, finish⟩ := bind_success rest
  have same : last = changed := Untouched.checkPartEnd_readonly _ _ _ _ _ _ ended
  subst last
  have recorded : changed = {s with changes := changed.changes} := by
    unfold changed
    rw [midEq]
  refine ⟨post, ?_, changed.changes, changed, by rw [← recorded]; exact ended⟩
  change (setVar (receiverAssigned prog v [])).run changed = _ at finish
  change Except.ok (ε := CheckError)
    ((), {changed with vars := setVar.go (receiverAssigned prog v []) mid.vars}) = _ at finish
  cases finish
  rw [vars, recorded]

end MojoGrimoire.Check
