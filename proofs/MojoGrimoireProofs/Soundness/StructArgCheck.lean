import MojoGrimoireProofs.Soundness.StructReadCheck
import MojoGrimoireProofs.Soundness.StructGrammar
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Check.CallCases

/-!
The check of a field read `p.f` of a borrowed struct parameter where an
argument goes. The checker finds the parameter in the frame, types the
place by the struct declarations and reads it, changing nothing; the
place has no element of an `Int` and no index. A `read` parameter cannot
change, so the check rejects the field passed to a `mut` parameter.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The variable a place of fields starts from is its root. -/
theorem placeRoot_of_fieldSteps {x : Name} : ∀ {p : Place} {steps : List Step},
    fieldSteps p = some (x, steps) → placeRoot p = some x
  | .var _, _, path => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at path
    rw [path.1]; rfl
  | .field q _, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    simp only [placeRoot]
    exact placeRoot_of_fieldSteps (p := q) hq
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- The parameter table and this operand's root variable agree on
the declared struct type, and its convention permits the intended use.
Other roots may include a receiver still under construction. -/
def StructParamRoot (access : Access → Prop) (P : List (Name × Ty)) (vars : List VarState) (a : Expr) : Prop :=
  ∀ (p : Place) x t v, a = .place p → placeRoot p = some x → P.lookup x = some t →
    vars.find? (·.name == x) = some v → v.ty = t ∧ access v.access ∧ ∃ S, v.ty = .struct S

abbrev ReadOnlyRoot := StructParamRoot (· = .readOnly)

abbrev ReadableRoot := StructParamRoot (fun a => a = .readOnly ∨ a = .mutable)

theorem LocalVars.readOnlyRoot {L R P vars a} (locals : LocalVars L R P vars) :
    ReadOnlyRoot P vars a := by
  intro _ x _ v _ _ named found
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  exact locals.struct (List.mem_of_find?_eq_some found) (by rwa [name])

theorem ReadOnlyRoot.readable {P vars a} (root : ReadOnlyRoot P vars a) : ReadableRoot P vars a := by
  intro p x t v place name decl found
  obtain ⟨ty, ro, struct⟩ := root p x t v place name decl found
  exact ⟨ty, .inl ro, struct⟩

end MojoGrimoire.Soundness
