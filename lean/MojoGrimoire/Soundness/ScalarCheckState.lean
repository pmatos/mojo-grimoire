import MojoGrimoire.Soundness.ScalarDeclCheck
import MojoGrimoire.Soundness.ScalarWritesJoin

/-!
Source checking begins with the parameters of the function, `read`,
`var` or `mut`, scalars none of whose names is a list variable. Fresh
declarations add an ordinary name of owned scalar type, or of a list of
scalars for a list variable. Scope exit and joins preserve those layout
facts, which suffice for later expression checks.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- The source variables of a function whose list variables are `L`:
owned locals or `read`, `var` or `mut` parameters, scalars or, when `L`
names them, lists of scalars, distinctly named, and never with the
compiler's reserved temporary prefix. -/
structure ScalarVars (L : List Name) (P : List (Name × Ty)) (vs : List VarState) : Prop where
  access : LocalVars L P vs
  ordinary : ∀ v ∈ vs, isTempName v.name = false
  distinct : (vs.map VarState.name).Nodup

/-- No temporary-name cell can activate the elaborated-code checker path. -/
theorem ScalarVars.noTemps {L P vars} (locals : ScalarVars L P vars) :
    vars.any (isTempName ·.name) = false := by simpa [List.any_eq_false] using locals.ordinary

/-- A fresh local, named like no struct parameter, an owned scalar not
among the list variables or an owned list of scalars among them, extends
the source variables. -/
theorem ScalarVars.push {L P vars x t init} (locals : ScalarVars L P vars)
    (fresh : ∀ u ∈ vars, u.name ≠ x) (ordinary : isTempName x = false) (notP : P.lookup x = none)
    (ty : x ∉ L ∧ (t = .int ∨ t = .bool) ∨ x ∈ L ∧ ∃ u, t = .list u ∧ (u = .int ∨ u = .bool)) :
    ScalarVars L P (scalarLocal x t init :: vars) := by
  constructor
  · intro v mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨.inl rfl, .inl ⟨notP, ty⟩⟩
    · exact locals.access _ mem
  · intro v mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ordinary
    · exact locals.ordinary _ mem
  · apply List.nodup_cons.mpr
    refine ⟨?_, locals.distinct⟩
    rintro h
    obtain ⟨v, mem, eq⟩ := List.mem_map.mp h
    exact fresh v mem eq

theorem ScalarVars.declare {L P vars x t init} (locals : ScalarVars L P vars)
    (fresh : ∀ u ∈ vars, u.name ≠ x) (ordinary : isTempName x = false) (notP : P.lookup x = none) (out : x ∉ L)
    (scalar : t = .int ∨ t = .bool) : ScalarVars L P (scalarLocal x t init :: vars) :=
  locals.push fresh ordinary notP (.inl ⟨out, scalar⟩)

/-- A checker state with the same local layout has the same source-local facts. -/
theorem ScalarVars.ofLayout {L P a b} (locals : ScalarVars L P a) (same : a.map scalarLayout = b.map scalarLayout) :
    ScalarVars L P b := by
  have original (v) (mem : v ∈ b) : ∃ w ∈ a, scalarLayout w = scalarLayout v := by
    have has := List.mem_map_of_mem (f := scalarLayout) mem
    rw [← same] at has
    exact List.mem_map.mp has
  constructor
  · intro v mem
    obtain ⟨w, hw, shape⟩ := original v mem
    obtain ⟨owned, type⟩ := locals.access w hw
    have name : w.name = v.name := congrArg Prod.fst shape
    have t : w.ty = v.ty := congrArg (fun x => x.2.1) shape
    have access : w.access = v.access := congrArg (fun x => x.2.2) shape
    exact ⟨access ▸ owned, name ▸ t ▸ access ▸ type⟩
  · intro v mem
    obtain ⟨w, hw, shape⟩ := original v mem
    have name : w.name = v.name := congrArg Prod.fst shape
    exact name ▸ locals.ordinary w hw
  · have names : a.map VarState.name = b.map VarState.name := by
      simpa [List.map_map, Function.comp_def, scalarLayout] using congrArg (List.map Prod.fst) same
    exact names ▸ locals.distinct

/-- Dropping a prefix of a source frame leaves a source frame. -/
theorem ScalarVars.drop {L P a} (locals : ScalarVars L P a) (k : Nat) : ScalarVars L P (a.drop k) := by
  refine ⟨fun v mem => locals.access v (List.mem_of_mem_drop mem),
    fun v mem => locals.ordinary v (List.mem_of_mem_drop mem), ?_⟩
  rw [List.map_drop]
  exact locals.distinct.sublist (List.drop_sublist ..)

end MojoGrimoire.Soundness
