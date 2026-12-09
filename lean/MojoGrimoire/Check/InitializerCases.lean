import MojoGrimoire.Check.ElaborationReceiverAccepted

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

/-- Passing the field declaration checks requires every field to have a
valid type. -/
theorem validFieldType_of_check {prog : Program} {sd : StructDecl} (checked : checkFieldDecls prog sd = .ok ())
    {field : Name × Ty} (member : field ∈ sd.fields) : validTy prog field.2 = true := by
  let loop := forIn sd.fields PUnit.unit fun field _ => checkFieldType prog field
  have ran : loop = .ok .unit := by
    unfold checkFieldDecls at checked
    obtain ⟨_, _, methods⟩ := ReceiverPreservation.bind_ok _ _ checked
    obtain ⟨_, _, deinits⟩ := ReceiverPreservation.bind_ok _ _ methods
    obtain ⟨_, _, inits⟩ := ReceiverPreservation.bind_ok _ _ deinits
    have finished : (loop >>= fun _ => pure ()) = .ok () := by
      cases repeated : repeatedInit prog sd <;>
        simp only [repeated, Bool.false_eq_true, ↓reduceIte] at inits
      · exact inits
      · cases inits
    obtain ⟨token, ran, _⟩ := ReceiverPreservation.bind_ok _ _ finished
    cases token
    exact ran
  have yields : ∀ a ∈ sd.fields, ∀ b, checkFieldType prog a = .ok b → b = .yield .unit := by
    rintro ⟨f, t⟩ _ b step
    cases h : validTy prog t <;> simp only [checkFieldType, h] at step <;> cases step
    rfl
  rcases field with ⟨f, t⟩
  have step := ((ValidationPreservation.list_steps sd.fields (checkFieldType prog) yields).mp ran) (f, t) member
  cases h : validTy prog t with
  | false => simp only [checkFieldType, h] at step; cases step
  | true => rfl

/-- Each direct struct field type used in an accepted program names a
declared struct. -/
theorem declaredFieldStruct_of_check {prog : Program} (ok : checkProgram prog = .ok ())
    {sd : StructDecl} (member : sd ∈ prog.structs) {f s : Name} (field : (f, .struct s) ∈ sd.fields) :
    ∃ nested, findStruct prog s = some nested := by
  obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨found, _⟩ := ReceiverPreservation.accepted_struct ok index sd atIndex
  obtain ⟨missing, checked⟩ := ReceiverPreservation.accepted_types ok
  obtain ⟨members, visits⟩ := ReceiverPreservation.schedule_struct prog index sd atIndex
  obtain ⟨d, lookup, fields⟩ := ReceiverPreservation.types_fields prog false missing checked index sd atIndex members visits
  rw [found] at lookup
  cases lookup
  exact Option.isSome_iff_exists.mp (validFieldType_of_check fields field)

/-- All struct field names are distinct in an accepted program. -/
theorem acceptedFieldsDistinct {prog : Program} (ok : checkProgram prog = .ok ()) :
    ∀ sd ∈ prog.structs, (sd.fields.map Prod.fst).Nodup := by
  intro sd member
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
  exact (ReceiverPreservation.accepted_struct ok index sd found).2

end MojoGrimoire.Check
