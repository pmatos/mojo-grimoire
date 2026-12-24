import MojoGrimoireProofs.Check.InitializerPaths
import MojoGrimoireProofs.Check.ElaborationReceiverExit
import MojoGrimoireProofs.Soundness.InitializerValue

/-!
The receiver of an initializer against its uninitialized parts. Every
blank slot at a declared field path of the receiver lies at or below one
of the parts that are still uninitialized (`ReceiverPathReady`). This
holds of the blank receiver, whose root is uninitialized
(`ReceiverPathReady.blank`), and an assignment at any declared field
path keeps it (`ReceiverPathReady.write`). A field that is initialized
holds a whole value even while another field is blank
(`ReceiverPathReady.read`), and once no part is uninitialized, as at the
end of the body, the receiver is whole (`ReceiverPathReady.whole`,
`ReceiverPathReady.whole_of_exit`).

These lemmas cover writes of whole values. A value return may also
clear the receiver before evaluating the replacement. In that case
`InitializerRecursion` uses `InitializerValue.blank` to restore the
layout with the root marked pending. Moves out of individual fields
remain outside the body grammar.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- At the active end-stage exit of a constructing receiver, the matching
runtime receiver is whole. -/
theorem ReceiverPathReady.whole_of_exit {prog : Program} {t : Ty} {v : Value}
    {s after : State} {self : VarState} (ok : checkProgram prog = .ok ())
    (ready : ReceiverPathReady prog t self.uninit v) (member : self ∈ s.vars)
    (out : self.access = .constructing) (active : ReceiverPreservation.ExitActive s = true)
    (ending : s.stage = .ends) (exit : (checkExit prog).run s = .ok ((), after)) : WholeValue prog t v := by
  have complete := (ReceiverPreservation.bindings_of_exit prog s active ending () after exit self member).1
  have pending := (complete (by rw [out]; rfl)).1
  rw [pending] at ready
  exact ready.whole ok

end MojoGrimoire.Soundness
