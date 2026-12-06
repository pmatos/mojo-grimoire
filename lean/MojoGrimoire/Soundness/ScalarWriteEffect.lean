import MojoGrimoire.Soundness.ScalarCheckState

/-!
A successful whole-variable assignment fills that variable, whether the
slot was previously blank or occupied. Every other local retains its
previous definite initialization and possible occupancy.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- An assignment to a name outside a scope cannot affect the scope. -/
theorem ScalarChanges.other (vars : List VarState) (x : Name)
    (outside : ∀ v ∈ vars, v.name ≠ x) : ScalarChanges (· == x) vars vars := by
  induction vars with
  | nil => exact .nil
  | cons v rest ih =>
    apply ScalarChanges.cons _ (ih fun u mem => outside u (.tail _ mem))
    exact ⟨rfl, id, by simp [beq_eq_false_iff_ne.mpr (outside v (.head _))]⟩

/-- At the name replaced by the checker, the assigned local becomes full;
there is no change in any other variable, including the remaining locals
of the same scope. -/
theorem ScalarChanges.assign {vars : List VarState} {old new : VarState}
    (names : (vars.map VarState.name).Nodup)
    (found : vars.find? (·.name == new.name) = some old) (same : scalarLayout old = scalarLayout new)
    (full : initialized new.uninit [] = true) (held : initialized new.held [] = false) :
    ScalarChanges (· == new.name) vars (setVar.go new vars) := by
  induction vars with
  | nil => simp at found
  | cons v rest ih =>
    have nameFacts := List.nodup_cons.mp names
    by_cases hit : v.name = new.name
    · have eq : v = old := by simpa [List.find?, hit] using found
      subst old
      simp only [setVar.go, hit, BEq.rfl, ite_true]
      refine .cons ⟨same, fun _ => full, ?_⟩ (ScalarChanges.other rest _ ?_)
      · simp [hit, held]
      · intro u member sameName
        apply nameFacts.1
        exact List.mem_map.mpr ⟨u, member, sameName.trans hit.symm⟩
    · have tail : rest.find? (·.name == new.name) = some old := by
        simpa [List.find?, beq_eq_false_iff_ne.mpr hit] using found
      simp only [setVar.go, beq_eq_false_iff_ne.mpr hit, Bool.false_eq_true, ite_false]
      exact .cons ⟨rfl, id, by simp [beq_eq_false_iff_ne.mpr hit]⟩ (ih nameFacts.2 tail)

/-- An assigned value satisfies the whole variable's new cell when the
checker records it as occupied. -/
theorem filledScalarCell {v : VarState} {w} (access : ScalarAccess v.access)
    (typed : ScalarValue v.ty w) (held : initialized v.held [] = false) : ScalarCell v w := by
  have scalar : v.ty = .int ∨ v.ty = .bool := by
    generalize h : v.ty = t at typed ⊢
    cases typed <;> simp
  exact ⟨access, .inl scalar, .inr (.scalar typed), fun _ => .scalar typed, by simp [held], fun _ => typed⟩

end MojoGrimoire.Soundness
