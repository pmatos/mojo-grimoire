import MojoGrimoire.Soundness.ScalarDeclCheck
import MojoGrimoire.Soundness.ScalarWritesJoin

/-!
Scalar source checking begins with the parameters of the function, held
by value, `read` or `var`. Fresh declarations add an ordinary name of
owned scalar type. Scope exit and joins preserve those layout facts,
which suffice for later expression checks.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Scalar source variables are owned locals or parameters passed by
value, distinctly named, and never use the compiler's reserved temporary
prefix. -/
structure ScalarVars (vs : List VarState) : Prop where
  access : ∀ v ∈ vs, ScalarAccess v.access ∧ (v.ty = .int ∨ v.ty = .bool)
  ordinary : ∀ v ∈ vs, isTempName v.name = false
  distinct : (vs.map VarState.name).Nodup

theorem ScalarVars.nil : ScalarVars [] := ⟨by simp, by simp, by simp⟩

/-- No temporary-name cell can activate the elaborated-code checker path. -/
theorem ScalarVars.noTemps {vars} (locals : ScalarVars vars) :
    vars.any (isTempName ·.name) = false := by simpa [List.any_eq_false] using locals.ordinary

theorem ScalarVars.declare {vars x t init} (locals : ScalarVars vars)
    (fresh : ∀ u ∈ vars, u.name ≠ x) (ordinary : isTempName x = false)
    (scalar : t = .int ∨ t = .bool) : ScalarVars (scalarLocal x t init :: vars) := by
  constructor
  · intro v mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨.inl rfl, scalar⟩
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

/-- A checker state with the same local layout has the same source-local facts. -/
theorem ScalarVars.ofLayout {a b} (locals : ScalarVars a) (same : a.map scalarLayout = b.map scalarLayout) :
    ScalarVars b := by
  have original (v) (mem : v ∈ b) : ∃ w ∈ a, scalarLayout w = scalarLayout v := by
    have has := List.mem_map_of_mem (f := scalarLayout) mem
    rw [← same] at has
    exact List.mem_map.mp has
  constructor
  · intro v mem
    obtain ⟨w, hw, shape⟩ := original v mem
    obtain ⟨owned, type⟩ := locals.access w hw
    have t : w.ty = v.ty := congrArg (fun x => x.2.1) shape
    have access : w.access = v.access := congrArg (fun x => x.2.2) shape
    exact ⟨access ▸ owned, t ▸ type⟩
  · intro v mem
    obtain ⟨w, hw, shape⟩ := original v mem
    have name : w.name = v.name := congrArg Prod.fst shape
    exact name ▸ locals.ordinary w hw
  · have names : a.map VarState.name = b.map VarState.name := by
      simpa [List.map_map, Function.comp_def, scalarLayout] using congrArg (List.map Prod.fst) same
    exact names ▸ locals.distinct

/-- Dropping a prefix of a source frame leaves a source frame. -/
theorem ScalarVars.drop {a} (locals : ScalarVars a) (k : Nat) : ScalarVars (a.drop k) := by
  refine ⟨fun v mem => locals.access v (List.mem_of_mem_drop mem),
    fun v mem => locals.ordinary v (List.mem_of_mem_drop mem), ?_⟩
  rw [List.map_drop]
  exact locals.distinct.sublist (List.drop_sublist ..)

end MojoGrimoire.Soundness
