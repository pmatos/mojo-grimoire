import MojoGrimoire.Soundness.ScalarFrame

/-!
When a checker joins two paths, every scalar still refers to the same
owned cell, but fewer cells may be definitely full or definitely empty.
Weakening transfers a concrete frame to this less precise description.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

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

/-- A store cell satisfying stronger information satisfies the weaker facts. -/
theorem ScalarCell.weaken {s w v} (cell : ScalarCell s v) (weaker : ScalarVarWeaker s w) :
    ScalarCell w v := by
  refine ⟨weaker.access ▸ cell.access, weaker.type ▸ cell.ty, ?_, ?_, ?_, ?_⟩
  · rw [weaker.type]
    exact cell.fits
  · intro full
    rw [weaker.type]
    exact cell.full (weaker.full full)
  · exact fun empty => cell.empty (weaker.empty empty)
  · intro borrowed
    rw [weaker.type]
    exact cell.borrowed (weaker.access ▸ borrowed)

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

/-- A struct parameter's cell fits a weaker description of it. -/
theorem StructCell.weaken {prog s w v} (cell : StructCell prog s v) (weaker : ScalarVarWeaker s w) :
    StructCell prog w v :=
  ⟨weaker.access ▸ cell.access, weaker.type ▸ cell.struct, weaker.type ▸ cell.whole⟩

/-- Every concrete environment consistent with the stronger description
satisfies the weaker frame on the same store. -/
theorem ScalarFrame.weaken {prog store ss ws env} (frame : ScalarFrame prog store ss env)
    (less : ScalarWeaker ss ws) : ScalarFrame prog store ws env := by
  refine ⟨less.names ▸ frame.names, less.names ▸ frame.distinct, fun w mem => ?_, frame.apart,
    frame.allocated, frame.noDeinit⟩
  obtain ⟨s, hs, h⟩ := less.mem mem
  obtain ⟨loc, v, found, slot, cell⟩ := frame.lookupAny hs
  have same : varBinding loc s = varBinding loc w := by simp [varBinding, h.type, h.access]
  exact ⟨loc, v, h.name ▸ same ▸ found, slot, cell.imp (·.weaken h) (·.weaken h)⟩

end MojoGrimoire.Soundness
