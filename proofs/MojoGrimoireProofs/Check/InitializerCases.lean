import MojoGrimoireProofs.Check.ElaborationReceiverAccepted

/-!
What acceptance says of the declared fields of a struct, for the receiver
of an initializer. Every field of an accepted struct has a valid type, so a
field of a struct type names a struct of the program, and the blank of the
receiver can be laid out field by field. The fields of each struct have
distinct names.

The initializer proofs of `Soundness/InitializerValue.lean` and
`Soundness/ReceiverPath.lean` reach the checker through these lemmas,
those of `Check/InitializerPaths.lean`, and the exit tests of
`Check/ElaborationReceiverExit.lean` (ADR-2026-12-04-1042). The body of an initializer, step 2b of #34
(`34-2b-body`), uses them in the shared proof.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- One step of the loop of `checkFieldDecls` over the fields: it rejects a
field whose type is not valid. -/
def checkFieldType (prog : Program) : Name × Ty → Except CheckError (ForInStep PUnit)
  | (_, t) => do
    unless validTy prog t do throw (typeError prog t)
    pure (.yield .unit)

end MojoGrimoire.Check
