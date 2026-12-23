import MojoGrimoireProofs.Check.ElaborationCallState
import MojoGrimoireProofs.Check.ElaborationReceiverAccepted
import MojoGrimoireProofs.Check.ElaborationReceiverBodies

/-!
The initializer selected for a struct occurs in the flow phase, including
when the recorded declaration order is incomplete. Its shape rules out
a missing result, so a reachable end with no loop exit outside a loop
must have passed the exit tests.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core ReceiverPreservation

/-- A struct with an explicit initializer has a visit to that initializer
in its scheduled members. The complete order counts it once and the
default order places it after the fields. -/
theorem schedule_initializer {prog : Program} {i : Nat} {sd : StructDecl} {fd : FunDecl}
    (atIndex : prog.structs[i]? = some sd) (init : sd.init = some fd) :
    ∃ ms, Decl.struct i ms ∈ prog.declOrder ∧ Member.init ∈ ms := by
  obtain ⟨ms, visit⟩ := schedule_struct prog i sd atIndex
  unfold Program.declOrder at visit ⊢
  split
  · rename_i complete
    rw [ite_eq_left complete] at visit
    have order := (Bool.and_eq_true_iff.mp complete).2
    simp only [Program.completeOrder, Bool.and_eq_true] at order
    have members := List.all_eq_true.mp order.2 _ visit
    simp only [List.getElem?_toArray, atIndex, Option.any_some, StructDecl.completeMembers,
      Bool.and_eq_true, beq_iff_eq] at members
    have count : 0 < ms.count .init := by simp [members.1.2, init]
    rw [List.count_eq_countP] at count
    obtain ⟨m, mem, isInit⟩ := List.countP_pos_iff.mp count
    refine ⟨ms, visit, ?_⟩
    cases m <;> first | exact mem | cases isInit
  · refine ⟨sd.defaultMembers, ?_, by simp [StructDecl.defaultMembers, init]⟩
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨(i, sd), ?_, rfl⟩
    exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
      ⟨List.getElem?_range (List.getElem?_eq_some_iff.mp atIndex).choose, atIndex⟩)

/-- The selected initializer contributes its own flow action to the
program's sequence of bodies. -/
theorem initializer_action {prog : Program} {sd : StructDecl} {fd : FunDecl}
    (member : sd ∈ prog.structs) (init : sd.init = some fd) :
    (sd.name ++ ".__init__", fun st => checkInit prog false .flow st sd.name fd) ∈
      declBodies prog false .flow := by
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨ms, visit, scheduled⟩ := schedule_initializer atIndex init
  apply List.mem_flatMap.mpr
  refine ⟨.struct i ms, visit, ?_⟩
  simp only [atIndex, List.mem_filterMap]
  exact ⟨.init, scheduled, by simp [memberCheck, init]⟩

end MojoGrimoire.Check
