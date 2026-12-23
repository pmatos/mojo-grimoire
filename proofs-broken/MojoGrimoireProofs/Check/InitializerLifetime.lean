import MojoGrimoireProofs.Check.EndJoin
import MojoGrimoireProofs.Check.InitializerPaths
import MojoGrimoireProofs.Check.PartsLinkedAssign
import MojoGrimoireProofs.Check.PartsLinkedMove

/-!
The old receiver of an initializer must be safe to destroy when a return
replaces it. A write leaves a held part at or above the destination.
Any remaining uninitialized part would then witness a partly built
receiver, preventing that replacement.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Writing a declared part of a receiver preserves the links between
its uninitialized parts, its held parts and its pieces. -/
theorem assigned_linked {prog : Program} {v : VarState} {q : Path}
    (ok : checkProgram prog = .ok ()) (linked : PartsLinked prog 0 v)
    (path : DeclaredPath prog v.ty q) : PartsLinked prog 0 (receiverAssigned prog v q) :=
  PartsLinked.assignedRecord (accepted_fields_distinct ok) linked path.valid

/-- At a reachable replacement, the end rule for the root is the
lifetime rule for the receiver itself. -/
theorem receiverMayEnd_of_part {prog : Program} {v : VarState} {s last : State}
    (linked : PartsLinked prog 0 v) (live : s.live = true) (flow : s.phase = .flow)
    (ending : s.stage = .ends) (ok : (checkPartEnd prog v []).run s = .ok ((), last)) :
    ReceiverMayEnd prog v := by
  have allParts (hs : List Path) : atOrBelow [] hs = hs := by
    unfold atOrBelow
    induction hs <;> simp [List.isPrefixOf, *]
  apply Bool.eq_false_iff.mpr
  intro bad
  simp [checkPartEnd, cannotEndPart, allParts, partTy, partsWithin_root linked.apart,
    partsWithin_root linked.heldApart, bad, flowThrowAt, flowCheckAt, live, flow, ending] at ok
  cases ok

end MojoGrimoire.Check
