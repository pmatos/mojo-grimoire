import MojoGrimoire.Check.KeepStmt
import MojoGrimoire.Check.ListElementWrite
import MojoGrimoire.Check.RefWrites

/-!
Assignment to a field of an initializer's receiver. A direct field path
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

/-- A direct field assignment to a receiver under construction keeps the
receiver's identity and access and initializes exactly the assigned path.
The property of the value check is passed on to the assignment. -/
theorem checkSimple_initializerField {prog : Program} {fd : FunDecl} {s s' : State}
    {v : VarState} {q : Place} {f : Name} {e : Expr} {u : Ty} {shape : Shape} {P : Prop}
    (found : s.vars.find? (·.name == (splitPlace (.field q f)).1) = some v)
    (out : v.access = .constructing) (flat : splitPlace.indexed (.field q f) = false)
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
    ∃ new : VarState, new.name = v.name ∧ new.ty = v.ty ∧ new.access = v.access ∧
      new.uninit = initPart prog v.uninit v.ty (splitPlace (.field q f)).2 ∧ P ∧
      s' = {s with vars := setVar.go new s.vars, changes := s'.changes} := by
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
  have direct := resolvePlace_local found (by simp [out])
  let changed := {mid with changes := mid.changes ++ [shape]}
  have change : (changePlace prog (.field q f)).run mid = .ok ((), changed) :=
    changePlace_known (by rw [vars]; exact direct) (by rw [shaped]; rfl)
      (RefFacts.invalidatedBy_varOrigins _ _ (by rw [vars]; exact origins))
  have lookup : (lookup (splitPlace (.field q f)).1).run changed = .ok (v, changed) := by
    rw [lookup_run, show changed.vars = s.vars from vars, found]
  rw [bind_value change, bind_value lookup] at rest
  simp only [out, flat, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at rest
  obtain ⟨⟨⟩, last, ended, finish⟩ := bind_success rest
  have same : last = changed := Untouched.checkPartEnd_readonly _ _ _ _ _ _ ended
  subst last
  have update {new : VarState} (run : (setVar new).run changed = .ok ((), s')) :
      s' = {s with vars := setVar.go new s.vars, changes := s'.changes} := by
    change Except.ok (ε := CheckError) ((), {changed with vars := setVar.go new mid.vars}) = _ at run
    cases run
    change {mid with vars := setVar.go new mid.vars, changes := changed.changes} = _
    rw [midEq]
  refine ⟨_, ?_, ?_, ?_, ?_, post, update finish⟩
  · rfl
  · rfl
  · exact out.symm
  · rfl

end MojoGrimoire.Check
