import MojoGrimoireProofs.Soundness.InitializerFrame
import MojoGrimoireProofs.Soundness.ScalarEval

/-!
When a returned construction does not read the receiver, its arguments
run after the old receiver has been cleared. The parameters stay in scope,
and none can be a local reference into the receiver.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {s s' : Check.State} {name : Name} {ps : List Param} {v w : VarState}

theorem placeRoot_reads : ∀ {p : Place} {x : Name},
    placeRoot p = some x → placeReads x p = true
  | .var _, _, h => by simp [placeRoot] at h; simp [placeReads, h]
  | .field q _, _, h => by
    simp only [placeRoot] at h
    simp only [placeReads, placeRoot_reads (p := q) h]
  | .index .., _, h | .transferred _, _, h => by simp [placeRoot] at h

end MojoGrimoire.Soundness
