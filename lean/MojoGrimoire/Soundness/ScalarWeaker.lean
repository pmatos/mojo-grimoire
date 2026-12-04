import MojoGrimoire.Soundness.ScalarFrame

/-!
When a checker joins two paths, every scalar still refers to the same
owned cell, but fewer cells may be definitely full or definitely empty.
Weakening transfers a concrete frame to this less precise description.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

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
  refine ⟨weaker.access.trans cell.owned, weaker.type ▸ cell.scalar, ?_, ?_, ?_⟩
  · rw [weaker.type]
    exact cell.fits
  · intro full
    rw [weaker.type]
    exact cell.full (weaker.full full)
  · exact fun empty => cell.empty (weaker.empty empty)

/-- The variables in both descriptions have the same names in the same order. -/
theorem ScalarWeaker.names {ss ws} (less : ScalarWeaker ss ws) :
    ws.map VarState.name = ss.map VarState.name := by
  induction less with
  | nil => rfl
  | cons head tail ih => simp [head.name, ih]

/-- Every concrete environment consistent with the stronger description
satisfies the weaker frame on the same store. -/
theorem ScalarFrame.weaken {store ss ws env} (frame : ScalarFrame store ss env)
    (less : ScalarWeaker ss ws) : ScalarFrame store ws env := by
  induction frame generalizing ws with
  | nil => cases less; exact .nil
  | cons tail fresh addr slot cell ih =>
    cases less with
    | cons h ht =>
      rw [← h.name, ← h.type]
      refine .cons (ih ht) ?_ addr slot (cell.weaken h)
      intro u mem eq
      have names := List.mem_map_of_mem (f := VarState.name) mem
      rw [ht.names] at names
      obtain ⟨v, member, same⟩ := List.mem_map.mp names
      exact fresh v member (same.trans (eq.trans h.name))

end MojoGrimoire.Soundness
