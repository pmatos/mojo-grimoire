import MojoGrimoireProofs.Soundness.ScalarFrame

/-!
When a checker joins two paths, every scalar still refers to the same
owned cell and every reference to the same origins, but fewer cells may be definitely full or definitely empty.
Weakening transfers a concrete frame to this less precise description.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Check.TypeCleanup

variable {prog : Program}

/-- Two descriptions of a scalar local, of which the second retains a
subset of the definite initialization and emptiness information. -/
structure ScalarVarWeaker (strong weak : VarState) : Prop where
  name : weak.name = strong.name
  type : weak.ty = strong.ty
  access : weak.access = strong.access
  full : initialized weak.uninit [] = true → initialized strong.uninit [] = true
  empty : initialized weak.held [] = true → initialized strong.held [] = true

/-- Scope order is preserved when a frame is weakened at a control-flow join. -/
inductive ScalarWeaker : List VarState → List VarState → Prop where
  | nil : ScalarWeaker [] []
  | cons {s w ss ws} (head : ScalarVarWeaker s w) (tail : ScalarWeaker ss ws) :
      ScalarWeaker (s :: ss) (w :: ws)

/-- The variables in both descriptions have the same names in the same order. -/
theorem ScalarWeaker.names {ss ws} (less : ScalarWeaker ss ws) :
    ws.map VarState.name = ss.map VarState.name := by
  induction less with
  | nil => rfl
  | cons head tail ih => simp [head.name, ih]

/-- Each weaker description weakens a stronger one of the same list. -/
theorem ScalarWeaker.mem {ss ws} (less : ScalarWeaker ss ws) {w : VarState} (mem : w ∈ ws) :
    ∃ s ∈ ss, ScalarVarWeaker s w := by
  induction less with
  | nil => simp at mem
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .head _, head⟩
    · obtain ⟨s, hs, h⟩ := ih mem
      exact ⟨s, .tail _ hs, h⟩

/-- A weaker description has the names, types and access of the stronger one. -/
theorem ScalarWeaker.aligned {ss ws} (less : ScalarWeaker ss ws) : Aligned ss ws := by
  induction less with
  | nil => rfl
  | cons head tail ih =>
    simp only [Aligned, List.map_cons, List.cons.injEq, bindingKey, head.name, head.type, head.access]
    exact ⟨trivial, ih⟩

/-- A borrow of a part fits a weaker description of it. -/
theorem BorrowCell.weaken {parts prog s w v} (cell : BorrowCell parts prog s v) (weaker : ScalarVarWeaker s w) :
    BorrowCell parts prog w v :=
  ⟨by rw [weaker.access, weaker.type]; exact cell.kind, weaker.type ▸ cell.whole⟩

end MojoGrimoire.Soundness
