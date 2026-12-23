import MojoGrimoireProofs.Check.PartsLinked
import MojoGrimoireProofs.Check.PartSplit
import MojoGrimoireProofs.Check.ElaborationFrame
import MojoGrimoireProofs.Check.ElaborationReceiverAccepted

/-!
A transfer out of a part keeps the invariant `PartsLinked` of the record
of its variable. The record after the transfer is
`MojoGrimoire.Check.ElaborationFrame.movedPart`, which a move and a destruction of a part
both leave (`move_visible`, `drop_visible`). The part must be a path along
the fields of the variable's type, and the program's structs must each
name a field once, so that the parts the transfer splits off stay apart;
an accepted program does (`accepted_fields_distinct`).

Every part strictly above the moved part has the moved part below it, so
it is split by a move. A part that may hold a value and is apart from the
moved part keeps the witness it had; one that the transfer splits off is
a field of a part strictly above the moved part.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core ElaborationFrame

/-- In an accepted program each type names each of its fields once, as
`PartsLinked.moved` and `PartsLinked.assigned` require. -/
theorem accepted_fields_distinct {prog : Program} (ok : checkProgram prog = .ok ()) (t : Ty) :
    (fieldNames prog t).Nodup := by
  cases t with
  | struct s =>
    cases found : findStruct prog s with
    | none => simp [fieldNames, found]
    | some sd =>
      obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some found)
      simpa [fieldNames, found] using (ReceiverPreservation.accepted_struct ok i sd at_i).2
  | _ => simp [fieldNames]

end MojoGrimoire.Check
