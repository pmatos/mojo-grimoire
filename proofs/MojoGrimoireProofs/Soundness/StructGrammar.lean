import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Soundness.StructFragment
import MojoGrimoireProofs.Soundness.StructReadCheck

/-!
The field reads of the struct fragment, seen by the checker and by the
run. The fragment types a place of fields by the fields that each struct
declares (`pathTy`); the checker types it the same way (`pathTy`), and
the run follows the path of its fields (`FieldPath`) from its variable.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The selected constructor takes the owned fields or all the explicit
parameters after the receiver. Neither signature returns a reference. -/
theorem constructSig {prog : Program} {f : Name} (cons : constructs prog f = true) :
    ∃ sd, Declares prog f sd ∧
      ((sd.init = none ∧
        (∀ d ∈ sd.fields, isView d.2 = false ∧ holdsPointer d.2 = false) ∧
        callSig prog f = .ok ⟨none, sd.fields.map fun (x, t) => ⟨.owned, x, t⟩, .struct f, none, false⟩) ∨
      ∃ fd, sd.init = some fd ∧ initializerEligible prog sd fd = true ∧
        callSig prog f = .ok ⟨none, fd.params.tail, .struct f, none, false⟩) := by
  simp only [constructs, Bool.and_eq_true, Option.any_eq_true] at cons
  obtain ⟨⟨⟨-, named⟩, -⟩, sd, found, _, parts⟩ := cons
  have ordinary := ordinaryName_callee named
  have found : Declares prog f sd := ⟨found, ordinary.unheld⟩
  refine ⟨sd, found, ?_⟩
  cases init : sd.init with
  | none =>
    rw [init] at parts
    have signature := Check.callSig_fieldwise ordinary found.found init (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parts).1).1
      (by rw [found.name]; exact List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parts).1).2)
      (List.any_eq_false.mpr fun d mem => by
        have kind := List.all_eq_true.mp (Bool.and_eq_true_iff.mp parts).2 d mem
        simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp kind).1).2)
    rw [found.name] at signature
    refine .inl ⟨rfl, fun d mem => ?_, signature⟩
    have kind := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp parts).2 d mem)
    refine ⟨?_, by simpa using kind.2⟩
    have kind := (Bool.and_eq_true_iff.mp kind.1).1
    revert kind
    cases d.2 <;> simp [isView]
  | some fd =>
    rw [init] at parts
    have eligible : initializerEligible prog sd fd = true := parts
    have signature := (initializerEligible_parts eligible).2.1
    rw [found.name] at signature
    exact .inr ⟨fd, rfl, eligible, Check.callSig_initializer ordinary found init signature⟩

/-- A forwarded struct is reached through fields alone, possibly none. -/
theorem forwardPlace_parts {prog P e} (h : forwardPlace prog P e = true) :
    ∃ p x t S, e = .place p ∧ placeRoot p = some x ∧ P.lookup x = some t ∧
      pathTy prog t p = some (.struct S) := by
  cases e <;> simp [forwardPlace, Option.any_eq_true] at h
  obtain ⟨x, root, t, named, u, typed, isStruct⟩ := h
  cases u <;> first | exact ⟨_, x, t, _, rfl, root, named, typed⟩ | cases isStruct

/-- A place of the fragment that starts from a variable through fields has
the path of those fields. -/
theorem fieldSteps_of_root {prog : Program} {t : Ty} : ∀ {p : Place} {x : Name} {u : Ty}, placeRoot p = some x →
    pathTy prog t p = some u → ∃ steps, fieldSteps p = some (x, steps)
  | .var y, x, _, h, _ => by
    simp only [placeRoot, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl⟩
  | .field q f, x, _, h, typed => by
    obtain ⟨_, _, before, -, -, -, named⟩ := pathTy_field typed
    obtain ⟨steps, hs⟩ := fieldSteps_of_root (p := q) h before
    exact ⟨steps ++ [.field f], by simp [fieldSteps, hs, named]⟩
  | .index .., _, _, h, _ | .transferred _, _, _, h, _ | .deref .., _, _, h, _ => by simp [placeRoot] at h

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
        obtain ⟨steps, hs⟩ := fieldSteps_of_root hx hu
        exact ⟨x, t, u, steps, ht, hs, hu, by simpa using scalar, fun _ h => Place.noConfusion h⟩
      · cases h
    · cases h

end MojoGrimoire.Soundness
