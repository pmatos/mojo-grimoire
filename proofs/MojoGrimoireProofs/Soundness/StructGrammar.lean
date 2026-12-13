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

/-- The selected constructor takes the owned fields or all the explicit
parameters after the receiver. Neither signature returns a reference. -/
theorem constructSig {prog : Program} {f : Name} (cons : constructs prog f = true) :
    ∃ sd, findStruct prog f = some sd ∧
      ((sd.init = none ∧
        callSig prog f = .ok ⟨none, sd.fields.map fun (x, t) => ⟨.owned, x, t⟩, .struct f, none, false⟩) ∨
      ∃ fd, sd.init = some fd ∧ initializerEligible prog sd fd = true ∧
        callSig prog f = .ok ⟨none, fd.params.tail, .struct f, none, false⟩) := by
  simp only [constructs, Bool.and_eq_true, Option.any_eq_true] at cons
  obtain ⟨-, sd, found, _, parts⟩ := cons
  refine ⟨sd, found, ?_⟩
  cases init : sd.init with
  | none =>
    rw [init] at parts
    exact .inl ⟨rfl, Check.callSig_fieldwise found init (Bool.and_eq_true_iff.mp parts).1⟩
  | some fd =>
    rw [init] at parts
    have eligible : initializerEligible prog sd fd = true := parts
    have signature := (initializerEligible_parts eligible).2.1
    rw [(Check.findStruct_some found).2] at signature
    exact .inr ⟨fd, rfl, eligible, Check.callSig_initializer found init signature⟩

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
theorem typeOfPath_of_pathTy {prog : Program} {t : Ty} : ∀ {p : Place} {u : Ty},
    pathTy prog t p = some u → typeOfPath prog t p = some u
  | .var _, u, h => h
  | .field q f, u, h => by
    simp only [pathTy] at h
    split at h
    · rename_i s hq
      have hq' := typeOfPath_of_pathTy hq
      simp only [typeOfPath, hq', Option.bind_some]
      cases found : findStruct prog s with
      | none => simp [found] at h
      | some sd =>
        simp only [found, Option.bind_some] at h
        rw [Check.fieldOf_found found h]
        rfl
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
