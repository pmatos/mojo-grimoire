import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Soundness.StructFragment
import MojoGrimoireProofs.Soundness.StructReadCheck

/-!
The field reads of the struct fragment, seen by the checker and by the
run. The fragment types a place of fields by the fields that each struct
declares (`pathTy`); the checker types it the same way (`typeOfPath`), and
the run follows the path of its fields (`FieldPath`) from its variable.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A forwarded struct is reached through fields alone, possibly none. -/
theorem forwardPlace_parts {prog P e} (h : forwardPlace prog P e = true) :
    ∃ p x t S, e = .place p ∧ placeRoot p = some x ∧ P.lookup x = some t ∧
      pathTy prog t p = some (.struct S) := by
  cases e <;> simp [forwardPlace, Option.any_eq_true] at h
  obtain ⟨x, root, t, named, u, typed, isStruct⟩ := h
  cases u <;> first | exact ⟨_, x, t, _, rfl, root, named, typed⟩ | cases isStruct

/-- A place that starts from a variable through fields has the path of
those fields. -/
theorem fieldSteps_of_root : ∀ {p : Place} {x : Name}, placeRoot p = some x →
    ∃ steps, fieldSteps p = some (x, steps)
  | .var y, x, h => by
    simp only [placeRoot, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl⟩
  | .field q f, x, h => by
    obtain ⟨steps, hs⟩ := fieldSteps_of_root (p := q) h
    exact ⟨steps ++ [.field f], by simp [fieldSteps, hs]⟩
  | .index .., _, h | .transferred _, _, h => by simp [placeRoot] at h

/-- The fragment and the checker give a place of fields the same type. -/
theorem typeOfPath_of_pathTy {prog : Program} (plain : PlainStructs prog) {t : Ty} : ∀ {p : Place} {u : Ty},
    pathTy prog t p = some u → typeOfPath prog t p = some u
  | .var _, u, h => h
  | .field q f, u, h => by
    simp only [pathTy] at h
    split at h
    · rename_i s hq
      have hq' := typeOfPath_of_pathTy plain hq
      obtain ⟨sd, found, typed⟩ := Option.bind_eq_some_iff.mp h
      have declared : prog.structs.find? (·.name == s) = some sd := plain.declares found
      simp only [typeOfPath, hq', declared, Option.bind_some]
      exact plain.declaredTy found typed
    · cases h
  | .index .., _, h | .transferred _, _, h => by simp [pathTy] at h

/-- A field read of the fragment starts from a struct parameter and reads
a scalar of the type that its path of fields leads to. -/
theorem fieldRead_parts {prog : Program} {P : List (Name × Ty)} {p : Place}
    (h : fieldRead prog P p = true) : ∃ x t u steps, P.lookup x = some t ∧
      fieldSteps p = some (x, steps) ∧ pathTy prog t p = some u ∧ (u = .int ∨ u = .bool) ∧
      ∀ y, p ≠ .var y := by
  match p, h with
  | .field q f, h =>
    simp only [fieldRead] at h
    split at h
    · rename_i x hx
      split at h
      · rename_i t ht
        obtain ⟨u, hu, scalar⟩ : ∃ u, pathTy prog t (.field q f) = some u ∧ (u == .int || u == .bool) = true := by
          cases hp : pathTy prog t (.field q f) with
          | none => simp [hp] at h
          | some u => exact ⟨u, rfl, by simpa [hp] using h⟩
        obtain ⟨steps, hs⟩ := fieldSteps_of_root hx
        exact ⟨x, t, u, steps, ht, hs, hu, by simpa using scalar, fun _ h => Place.noConfusion h⟩
      · cases h
    · cases h

end MojoGrimoire.Soundness
