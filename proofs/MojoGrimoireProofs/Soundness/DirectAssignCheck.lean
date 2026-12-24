import MojoGrimoireProofs.Check.InitializerLifetime
import MojoGrimoireProofs.Soundness.ScalarAssignCheck
import MojoGrimoireProofs.Soundness.StructArgCheck
import MojoGrimoireProofs.Soundness.StructArgument

/-!
An assignment to a variable or to a path of its fields. The successful
check of the value may record changes, but leaves every variable in place
for the assignment to update: only the parts recorded for the assigned path
change. This covers a field of an initializer's receiver, a mutable
parameter, and the assignment to `self` that a value return makes.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck ScalarStmtCheck ScalarAssign

/-- A path of fields goes through no setter. -/
theorem rejectSetterOnly_fields (prog : Program) {x : Name} : ∀ {p : Place} {steps : List Interp.Step},
    fieldSteps p = some (x, steps) → rejectSetterOnly prog p = pure ()
  | .var _, _, _ => rfl
  | .field q f, _, path => by
    obtain ⟨⟨y, inner⟩, hq, -⟩ := fieldSteps_field path
    rw [rejectSetterOnly]
    exact rejectSetterOnly_fields prog hq
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path
  | .deref .., _, _ => rfl

/-- A field named like a method that is bound to its list is refused only
on a list, and the test reads the state. -/
theorem boundMethodPrefix {prog : Program} {s s' : Check.State} {q : Place} {f : Name} (rest : CheckM Unit)
    (ok : (if boundListMethod f = true then do
        if (← operandTy prog (.place q)) matches some (.list _) then
          throw (.immutablePlace (.field q f))
          rest
        else rest
      else rest : CheckM Unit).run s = .ok ((), s')) : rest.run s = .ok ((), s') := by
  split at ok
  · obtain ⟨t, mid, read, ok⟩ := bind_ok ok
    cases CallInput.operandTy_place_readonly prog q s mid t read
    split at ok
    · obtain ⟨_, _, never, _⟩ := bind_ok ok
      cases never
    · exact ok
  · exact ok

/-- The steps of an assignment to a variable or to its fields: the target
may change, the value has the type at the path, the old value passes the
end test, and the variable's record is the assigned one. -/
theorem assignedDirect {prog : Program} {s s' : Check.State} {p : Place} {x : Name} {steps : List Interp.Step}
    {v : VarState} {e : Expr} {u : Ty} {Q : Ty → Prop}
    (found : s.vars.find? (·.name == x) = some v)
    (notAlias : ∀ os ss m tmp, v.access ≠ .alias os ss m tmp) (single : ∀ os, v.access ≠ .iteratorArray os)
    (noView : isView v.ty = false)
    (path : fieldSteps p = some (x, steps)) (typed : pathTy prog v.ty p = some u)
    (origins : RefFacts.VarOrigins s.vars)
    (valueMode : checkExprAs prog false e false (some p) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none) (fixed : ∀ t, Q t → fixedTy t = true)
    (checked : CheckReads (checkExpr prog e) (booked s ⟨s.slotted, s.slotFrom, standingLiteral e⟩) Q)
    (ok : (checkAssign prog p e).run s = .ok ((), s')) :
    v.access.canChange = true ∧ Q u ∧
      s' = {s with vars := setVar.go (receiverAssigned prog v (splitPlace p).2) s.vars, changes := s'.changes} ∧
      ∃ c t, (checkPartEnd prog v (splitPlace p).2).run {s with changes := c} = .ok ((), t) := by
  obtain ⟨root, flat⟩ := splitPlace_fields path
  have getter := throughGetter_fields prog path
  have indices : checkIndices prog p = pure () := by
    rw [Check.checkIndices_eq, getter, pure_bind]
    exact indicesOf_fields prog _ path
  have placed (k : Booking) (c : ChangeLog) : (Check.placeTy prog p).run {booked s k with changes := c} =
      .ok (u, {booked s k with changes := c}) :=
    placeTy_fields (s := {booked s k with changes := c}) found p steps u path typed
  have target (k : Booking) : CheckReads (Check.placeTy prog p) (booked s k) (· = u) :=
    CheckReads.ofRun (placed k) rfl
  have marked : mark.run s = .ok (s.changes.length, s) := rfl
  have record (c : ChangeLog) : (changePlace prog p).run {s with changes := c} =
      .ok ((), {s with changes := c.push (x, (splitPlace p).2.map ShapeStep.field)}) :=
    changePlace_known (s := {s with changes := c}) (by rw [root]; exact found) notAlias
      (by rw [root, (shapeOf_fields prog path).1]; rfl) root.symm
      (RefFacts.invalidatedBy_varOrigins _ origins)
  have settled (c : ChangeLog) {new : VarState}
      (update : (setVar new).run {s with changes := c} = .ok ((), s')) :
      s' = {s with vars := setVar.go new s.vars, changes := s'.changes} := by
    change Except.ok (ε := CheckError) ((), {s with vars := setVar.go new s.vars, changes := c}) = _ at update
    cases update
    rfl
  have again (c : ChangeLog) : (Check.lookup (splitPlace p).1).run {s with changes := c} =
      .ok (v, {s with changes := c}) := by
    rw [root]; exact lookup_found (s := {s with changes := c}) found
  have here : (Check.placeTy prog p).run s = .ok (u, s) :=
    placeTy_fields (s := s) found p steps u path typed
  unfold checkAssign at ok
  cases p with
  | index | transferred | deref => simp [fieldSteps] at path
  | _ => ?_
  case' var y =>
    cases root
    have range : rangeIndexBase prog (.var y) = pure none := rfl
    have bare : bareIntElemIndices prog (.var y) = pure (.var y) := rfl
    simp only [valueMode, Check.rejectSubscriptTarget_var prog y, rejectSetterOnly, valueSubscript, range, bare,
      indices, pure_bind, noList, wrong, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at ok
    replace ok := ScalarAssign.declarationPrefix y e _ ok
    rw [bindOk _ marked, bindOk _ (lookup_found found : (Check.lookup y).run s = .ok (v, s))] at ok
    simp only [noView, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok
    next iter => exact absurd (congrArg Prod.snd iter) (notAlias _ _ _ _)
  case' field q f =>
    have range : rangeIndexBase prog (.field q f) = pure none := rfl
    have bare : bareIntElemIndices prog (.field q f) = pure (.field q f) := rfl
    have reject : rejectSubscriptTarget prog (.field q f) = pure () := rfl
    simp only [valueMode, reject, rejectSetterOnly_fields prog path, valueSubscript, range, bare, indices, getter,
      pure_bind, noList, wrong, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at ok
    rw [bindOk _ marked] at ok
    replace ok := boundMethodPrefix _ ok
    rw [bindOk _ here] at ok
  all_goals
    obtain ⟨⟨⟩, mid, writable, ok⟩ := bind_ok ok
    obtain ⟨midEq, canChange⟩ := requireMutableReads _ .call s s.changes () mid writable
    generalize mid.changes = a at midEq
    subst mid
    rw [bindOk _ (placeTy_fields (s := {s with changes := a}) found _ steps u path typed)] at ok
    obtain ⟨⟨⟩, conv, converted, ok⟩ := bind_ok ok
    obtain ⟨convEq, -⟩ := convertLiteral_reads prog u e s a _ _ converted
    generalize conv.changes = b at convEq
    subst conv
    obtain ⟨⟨⟩, mid, rightOk, ok⟩ := bind_ok ok
    obtain ⟨midEq, typed⟩ := standingReads (assignmentValueReads fixed (target _) checked) b () mid rightOk
    generalize mid.changes = c at midEq
    subst mid
    rw [bindOk _ (again c)] at ok
    split at ok
    next arr => exact absurd arr (single _)
    obtain ⟨⟨⟩, afterBuild, built, ok⟩ := bind_ok ok
    obtain ⟨buildEq, -⟩ := constructedReads prog _ e s c () afterBuild built
    generalize afterBuild.changes = d at buildEq
    subst afterBuild
    obtain ⟨⟨⟩, afterKept, unchanged, ok⟩ := bind_ok ok
    obtain ⟨keptEq, -⟩ := requireUnchangedReads prog _ s.changes.length s d () afterKept unchanged
    generalize afterKept.changes = d' at keptEq
    subst afterKept
    rw [bindOk _ (record d'), bindOk _ (again _)] at ok
    simp only [flat, Bool.false_or, origins.plain v (List.mem_of_find?_eq_some found), Bool.false_eq_true, ite_false,
      bind_pure_unit] at ok
    split at ok
    case' isTrue =>
      obtain ⟨⟨⟩, left, abandoned, ok⟩ := bind_ok ok
      obtain ⟨leftEq, -⟩ := abandonedReads prog s v _ () left abandoned
      generalize left.changes = d at leftEq
      subst left
    all_goals
      obtain ⟨⟨⟩, last, ended, stored⟩ := bind_ok ok
      obtain ⟨lastEq, -⟩ := endGateReads _ _ s _ () last ended
      generalize last.changes = d at lastEq
      subst last
      exact ⟨canChange v (by first | exact found | exact root ▸ found), typed, settled _ stored, _, _, ended⟩

end MojoGrimoire.Soundness
