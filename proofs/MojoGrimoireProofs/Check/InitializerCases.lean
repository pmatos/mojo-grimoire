import MojoGrimoireProofs.Check.AcceptedStructs

/-!
What acceptance says of the declared fields of a struct, for the receiver
of an initializer. A field of a struct type names a struct of a program of
plain structs, and the blank of the receiver can be laid out field by
field. The fields of each accepted struct have distinct names.

The initializer proofs of `Soundness/InitializerValue.lean` and
`Soundness/ReceiverPath.lean` reach the checker through these lemmas,
those of `Check/InitializerPaths.lean`, and the exit tests of
`Check/ElaborationReceiverExit.lean` (ADR-2026-12-04-1042). The body of an initializer, step 2b of #34
(`34-2b-body`), uses them in the shared proof.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Each struct field type of a program of plain structs names a declared
struct. -/
theorem PlainStructs.declaredField {prog : Program} (structs : PlainStructs prog)
    {sd : StructDecl} (member : sd ∈ prog.structs) {f s : Name} (field : (f, .struct s) ∈ sd.fields) :
    ∃ nested, Check.Declares prog s nested := by
  obtain ⟨nested, found⟩ := Option.isSome_iff_exists.mp (structs.known sd member f s field)
  exact ⟨nested, structs.declares found⟩

/-- All struct field names are distinct in an accepted program. -/
theorem acceptedFieldsDistinct {prog : Program} (ok : checkProgram prog = .ok ()) :
    ∀ sd ∈ prog.structs, (sd.fields.map Prod.fst).Nodup :=
  fun _ member => (StructsAccepted.accepted_struct ok member).2.1

end MojoGrimoire.Check
