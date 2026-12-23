import MojoGrimoireProofs.Soundness.ScalarFrame

/-!
When a checker joins two paths, every scalar still refers to the same
owned cell and every reference to the same origins, but fewer cells may be definitely full or definitely empty.
Weakening transfers a concrete frame to this less precise description.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Check.TypeCleanup

variable {prog : Program}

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

/-- Every concrete environment consistent with the stronger description
satisfies the weaker frame on the same store. -/
theorem ScalarFrameAt.weaken {parts prog store ss ws env} (frame : ScalarFrameAt parts prog store ss env)
    (less : ScalarWeaker ss ws) : ScalarFrameAt parts prog store ws env := by
  have aligned := less.aligned
  refine ⟨less.names ▸ frame.names, less.names ▸ frame.distinct, fun w mem access => ?_,
    fun w mem access => ?_, frame.apart.aligned aligned, frame.refs.aligned aligned,
    frame.positional.aligned aligned, frame.allocated, frame.noDeinit⟩
  · obtain ⟨s, hs, h⟩ := less.mem mem
    obtain ⟨r, v, found, slot, cell⟩ := frame.lookupAny hs (h.access ▸ access)
    have same : partBinding r s = partBinding r w := by simp [partBinding, h.type, h.access]
    exact ⟨r, v, h.name ▸ same ▸ found, slot,
      cell.imp (fun ⟨root, c⟩ => ⟨root, c.weaken h⟩) (fun ⟨c, rt⟩ => ⟨c.weaken h, rt⟩)⟩
  · obtain ⟨s, hs, h⟩ := less.mem mem
    obtain ⟨b, found, ⟨alias, owned, ref⟩⟩ := frame.refBindings s hs (h.access ▸ access)
    exact ⟨b, h.name ▸ found, ⟨h.access ▸ alias, owned, ref⟩⟩

end MojoGrimoire.Soundness
