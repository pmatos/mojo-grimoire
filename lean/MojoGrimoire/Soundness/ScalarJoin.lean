import MojoGrimoire.Soundness.ScalarWeaker

/-!
The checker joins a branch's possibly uninitialized and possibly held
parts with those of the other branch. At a scalar root this amounts to
requiring the definite property on both paths. A loop's may-join instead
keeps the incoming initialization requirement.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- At the root, any listed part prevents definite initialization. -/
theorem initialized_root (parts : List Path) : initialized parts [] = parts.isEmpty := by
  cases parts <;> simp [initialized]

/-- Recording a missing part always gives a nonempty list of missing parts. -/
theorem uninitialize_has_part (parts : List Path) (p : Path) : (uninitialize parts p).isEmpty = false := by
  cases parts with
  | nil => simp [uninitialize]
  | cons a rest =>
    unfold uninitialize
    split <;> rfl

/-- A root is definitely initialized after joining paths exactly when
it was definitely initialized down both paths. -/
theorem initialized_join_root (a b : List Path) :
    initialized (joinUninit a b) [] = (initialized a [] && initialized b []) := by
  simp only [initialized_root]
  induction b generalizing a with
  | nil => simp [joinUninit]
  | cons p rest ih =>
    change (joinUninit (uninitialize a p) rest).isEmpty = _
    simp [ih, uninitialize_has_part]

/-- The non-flow-sensitive part of the variable needed to align two paths. -/
def scalarLayout (v : VarState) : Name × Ty × Access := (v.name, v.ty, v.access)

/-- Lists of variables of the same layout have the same names. -/
theorem layout_names {a b : List VarState} (same : a.map scalarLayout = b.map scalarLayout) :
    a.map VarState.name = b.map VarState.name := by
  simpa [List.map_map, Function.comp_def, scalarLayout] using congrArg (List.map Prod.fst) same

/-- A variable entering a branch join satisfies the resulting less precise facts. -/
theorem scalarJoin_pair (v w : VarState) (layout : scalarLayout v = scalarLayout w) :
    let joined := {joinMay v w with uninit := joinUninit v.uninit w.uninit}
    ScalarVarWeaker v joined ∧ ScalarVarWeaker w joined := by
  have name := congrArg Prod.fst layout
  have type := congrArg (fun x => x.2.1) layout
  have access := congrArg (fun x => x.2.2) layout
  constructor
  · exact ⟨rfl, rfl, rfl, fun h => (Bool.and_eq_true_iff.mp ((initialized_join_root ..) ▸ h)).1,
      fun h => (Bool.and_eq_true_iff.mp ((initialized_join_root ..) ▸ h)).1⟩
  · exact ⟨name, type, access, fun h => (Bool.and_eq_true_iff.mp ((initialized_join_root ..) ▸ h)).2,
      fun h => (Bool.and_eq_true_iff.mp ((initialized_join_root ..) ▸ h)).2⟩

/-- Both branches weaken to the variables chosen by the executable join. -/
theorem scalarJoin_branches (a b : List VarState) (layout : a.map scalarLayout = b.map scalarLayout) :
    let vars := a.zipWith (fun v w => {joinMay v w with uninit := joinUninit v.uninit w.uninit}) b
    ScalarWeaker a vars ∧ ScalarWeaker b vars := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨.nil, .nil⟩
    | cons => simp at layout
  | cons v rest ih =>
    cases b with
    | nil => simp at layout
    | cons w tail =>
      obtain ⟨same, restSame⟩ := List.cons.inj layout
      obtain ⟨left, right⟩ := scalarJoin_pair v w same
      obtain ⟨ls, rs⟩ := ih tail restSame
      exact ⟨.cons left ls, .cons right rs⟩

/-- The first loop check's incoming state weakens to its head, which keeps
the incoming definite-initialization requirements and joins the held slots. -/
theorem scalarMay_before (a b : List VarState) (layout : a.map scalarLayout = b.map scalarLayout) :
    ScalarWeaker a (a.zipWith joinMay b) := by
  induction a generalizing b with
  | nil => cases b <;> first | exact .nil | simp at layout
  | cons v rest ih =>
    cases b with
    | nil => simp at layout
    | cons w tail =>
      obtain ⟨_, restSame⟩ := List.cons.inj layout
      exact .cons ⟨rfl, rfl, rfl, id,
        fun h => (Bool.and_eq_true_iff.mp ((initialized_join_root ..) ▸ h)).1⟩ (ih tail restSame)

/-- A body exit with every previously initialized root still full also
satisfies the head created from the incoming variables and that exit. -/
theorem scalarMay_after (a b : List VarState) (layout : a.map scalarLayout = b.map scalarLayout)
    (full : ∀ vw ∈ a.zip b, initialized vw.1.uninit [] = true → initialized vw.2.uninit [] = true) :
    ScalarWeaker b (a.zipWith joinMay b) := by
  induction a generalizing b with
  | nil => cases b <;> first | exact .nil | simp at layout
  | cons v rest ih =>
    cases b with
    | nil => simp at layout
    | cons w tail =>
      obtain ⟨same, restSame⟩ := List.cons.inj layout
      apply ScalarWeaker.cons
      · exact ⟨congrArg Prod.fst same, congrArg (fun x => x.2.1) same,
          congrArg (fun x => x.2.2) same, full _ (.head _),
          fun h => (Bool.and_eq_true_iff.mp ((initialized_join_root ..) ▸ h)).2⟩
      · exact ih tail restSame (fun vw mem => full vw (.tail _ mem))

end MojoGrimoire.Soundness
