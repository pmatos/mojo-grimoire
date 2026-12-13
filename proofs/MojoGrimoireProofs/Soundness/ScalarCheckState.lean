import MojoGrimoireProofs.Soundness.ScalarDeclCheck
import MojoGrimoireProofs.Soundness.ScalarWritesJoin

/-!
Source checking begins with the parameters of the function, `read`,
`var` or `mut`, scalars none of whose names is a list variable. Fresh
declarations add an ordinary name of owned scalar type, or of a list of
scalars for a list variable, and a `ref` binding adds a reference to a
scalar, into one whole variable. Scope exit and joins preserve those
layout facts, which suffice for later expression checks.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- The source variables of a function whose list variables are `L` and
whose references are `R`: owned locals or `read`, `var` or `mut`
parameters, scalars or, when `L` names them, lists of scalars, or
references of `R`, distinctly named, and never with the compiler's
reserved temporary prefix. -/
structure ScalarVars (L R : List Name) (P : List (Name × Ty)) (vs : List VarState) : Prop where
  access : LocalVars L R P vs
  ordinary : ∀ v ∈ vs, isTempName v.name = false
  distinct : (vs.map VarState.name).Nodup

/-- No temporary-name cell can activate the elaborated-code checker path. -/
theorem ScalarVars.noTemps {L R P vars} (locals : ScalarVars L R P vars) :
    vars.any (isTempName ·.name) = false := by simpa [List.any_eq_false] using locals.ordinary

/-- A fresh variable of an ordinary name that is a local or a reference
of the function extends its source variables. -/
theorem ScalarVars.cons {L R P vars} {v : VarState} (locals : ScalarVars L R P vars)
    (fresh : ∀ u ∈ vars, u.name ≠ v.name) (ordinary : isTempName v.name = false)
    (kind : LocalVars L R P [v]) : ScalarVars L R P (v :: vars) := by
  constructor
  · intro u mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact kind u (.head _)
    · exact locals.access _ mem
  · intro u mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ordinary
    · exact locals.ordinary _ mem
  · apply List.nodup_cons.mpr
    refine ⟨?_, locals.distinct⟩
    rintro h
    obtain ⟨u, mem, eq⟩ := List.mem_map.mp h
    exact fresh u mem eq

/-- A fresh local, named like no struct parameter, an owned scalar not
among the list variables or an owned list of scalars among them, extends
the source variables. -/
theorem ScalarVars.push {L R P vars x t init} (locals : ScalarVars L R P vars)
    (fresh : ∀ u ∈ vars, u.name ≠ x) (ordinary : isTempName x = false) (notP : P.lookup x = none)
    (notR : x ∉ R)
    (ty : x ∉ L ∧ (t = .int ∨ t = .bool) ∨ x ∈ L ∧ ∃ u, t = .list u ∧ (u = .int ∨ u = .bool)) :
    ScalarVars L R P (scalarLocal x t init :: vars) :=
  locals.cons fresh ordinary fun _ mem => by
    rcases List.mem_singleton.mp mem with rfl
    exact .inl ⟨.inl rfl, notR, .inl ⟨notP, ty⟩⟩

theorem ScalarVars.declare {L R P vars x t init} (locals : ScalarVars L R P vars)
    (fresh : ∀ u ∈ vars, u.name ≠ x) (ordinary : isTempName x = false) (notP : P.lookup x = none) (out : x ∉ L)
    (notR : x ∉ R) (scalar : t = .int ∨ t = .bool) : ScalarVars L R P (scalarLocal x t init :: vars) :=
  locals.push fresh ordinary notP notR (.inl ⟨out, scalar⟩)

/-- A checker state with the same local layout has the same source-local facts. -/
theorem ScalarVars.ofLayout {L R P a b} (locals : ScalarVars L R P a) (same : a.map scalarLayout = b.map scalarLayout) :
    ScalarVars L R P b := by
  have original (v) (mem : v ∈ b) : ∃ w ∈ a, scalarLayout w = scalarLayout v := by
    have has := List.mem_map_of_mem (f := scalarLayout) mem
    rw [← same] at has
    exact List.mem_map.mp has
  constructor
  · intro v mem
    obtain ⟨w, hw, shape⟩ := original v mem
    have name : w.name = v.name := congrArg Prod.fst shape
    have t : w.ty = v.ty := congrArg (fun x => x.2.1) shape
    have access : w.access = v.access := congrArg (fun x => x.2.2) shape
    rcases locals.access w hw with ⟨owned, notR, type⟩ | ⟨inR, notL, notP, ty, y, m, sub, alias⟩
    · exact .inl ⟨access ▸ owned, name ▸ notR, name ▸ t ▸ access ▸ type⟩
    · exact .inr ⟨name ▸ inR, name ▸ notL, name ▸ notP, t ▸ ty, y, m, sub, access ▸ alias⟩
  · intro v mem
    obtain ⟨w, hw, shape⟩ := original v mem
    have name : w.name = v.name := congrArg Prod.fst shape
    exact name ▸ locals.ordinary w hw
  · have names : a.map VarState.name = b.map VarState.name := by
      simpa [List.map_map, Function.comp_def, scalarLayout] using congrArg (List.map Prod.fst) same
    exact names ▸ locals.distinct

/-- Dropping a prefix of a source frame leaves a source frame. -/
theorem ScalarVars.drop {L R P a} (locals : ScalarVars L R P a) (k : Nat) : ScalarVars L R P (a.drop k) := by
  refine ⟨fun v mem => locals.access v (List.mem_of_mem_drop mem),
    fun v mem => locals.ordinary v (List.mem_of_mem_drop mem), ?_⟩
  rw [List.map_drop]
  exact locals.distinct.sublist (List.drop_sublist ..)

end MojoGrimoire.Soundness
