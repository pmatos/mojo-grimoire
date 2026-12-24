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

/-- A blank part left after writing a whole value is apart from the
written path: neither is a prefix of the other. -/
theorem blank_after_set_apart {v next w : Value} {write blank : Path}
    (set : v.set (write.map Step.field) w = some next) (whole : w.initialized = true)
    (missing : next.get (blank.map Step.field) = some .uninit) :
    (¬ write <+: blank) ∧ (¬ blank <+: write) := by
  constructor
  · intro below
    obtain ⟨tail, rfl⟩ := below
    rw [get_field_append, get_set _ _ set, Option.bind_some] at missing
    exact initializedPath_not_blank w tail whole missing
  · intro above
    obtain ⟨tail, rfl⟩ := above
    have read := get_set _ _ set
    have absent : Value.uninit.get (tail.map Step.field) = some .uninit := by cases tail <;> rfl
    rw [get_field_append, missing, Option.bind_some, absent] at read
    have eq := Option.some.inj read
    rw [← eq] at whole
    cases whole

/-- Replacing a declared path with a whole value preserves coverage of
each remaining blank slot by the updated checker state. -/
theorem ReceiverPathReady.set {prog : Program} {t u : Ty} {pending : List Path} {path : Path}
    {v next w : Value} (prior : ReceiverPathReady prog t pending v)
    (set : v.set (path.map Step.field) w = some next) (typed : InitializerValue prog t next)
    (whole : WholeValue prog u w) : ReceiverPathReady prog t (initPart prog pending t path) next := by
  refine ⟨typed, ?_⟩
  intro q qType declared missing
  obtain ⟨writtenApart, blankApart⟩ := blank_after_set_apart set whole.initialized missing
  have fieldSteps {a b : Path} : a.map Step.field <+: b.map Step.field ↔ a <+: b :=
    List.prefix_map_iff_of_injective fun _ _ => Step.field.inj
  have away : Diverge (path.map Step.field) (q.map Step.field) :=
    ⟨fun h => writtenApart (fieldSteps.mp h), fun h => blankApart (fieldSteps.mp h)⟩
  have unchanged := get_set_apart w (path.map Step.field) (q.map Step.field) away set
  exact initPart_preserves_cover declared.declaredNames writtenApart blankApart
    (prior.covered declared (unchanged.symm.trans missing))

/-- The actual field write preserves typed blank-slot coverage and spares
the preexisting parts apart from its target. -/
theorem ReceiverPathReady.write {prog : Program} {t u : Ty} {pending : List Path} {path : Path}
    {m : Machine} {loc : Nat} {v w : Value} (ok : checkProgram prog = .ok ())
    (prior : ReceiverPathReady prog t pending v) (slot : m.store[loc]? = some v)
    (declared : FieldPath prog t (path.map Step.field) u) (whole : WholeValue prog u w) :
    let r : Ref := ⟨loc, path.map Step.field⟩
    Executes (writeRef r w) m (fun _ store =>
      partAt store r = some w ∧
        (∃ next, store[loc]? = some next ∧ ReceiverPathReady prog t (initPart prog pending t path) next) ∧
        Spares [r] m.store store) := by
  obtain ⟨next, set, typed⟩ :=
    InitializerValue.setField declared (acceptedFieldsDistinct ok) prior.typed whole
  let r : Ref := ⟨loc, path.map Step.field⟩
  dsimp only
  intro depth
  have steps := (prior.typed.writeField_of_check (r := r) ok whole slot declared) depth
  have update := writeRun (m := {m with depth}) (r := r) slot set
  change ExecResult depth _ _ ((writeRef r w).run {m with depth}) at steps ⊢
  rw [update] at steps ⊢
  have bound := (getElem?_eq_some_iff.mp slot).choose
  exact ⟨steps.1, steps.2.1, ⟨next, by simp [r, bound], prior.set set typed whole⟩, steps.2.2.2⟩

/-- A typed receiver is whole once the checker clears all pending paths. -/
theorem ReceiverPathReady.whole {prog : Program} {t : Ty} {v : Value}
    (ok : checkProgram prog = .ok ()) (ready : ReceiverPathReady prog t [] v) : WholeValue prog t v := by
  exact InitializerValue.whole_of_noBlank (acceptedFieldsDistinct ok) ready.typed (fun path => ready.noBlank path)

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

/-- A declared field the checker marks initialized holds a whole value,
even while a different field of the receiver remains blank. -/
theorem ReceiverPathReady.read {prog : Program} {t u : Ty} {pending : List Path} {path : Path} {v : Value}
    (ok : checkProgram prog = .ok ()) (prior : ReceiverPathReady prog t pending v)
    (declared : FieldPath prog t (path.map Step.field) u) (ready : initialized pending path = true) :
    ∃ w, v.get (path.map Step.field) = some w ∧ WholeValue prog u w := by
  obtain ⟨part, read, typed⟩ := InitializerValue.getField declared prior.typed
  refine ⟨part, read, InitializerValue.whole_of_noBlank (acceptedFieldsDistinct ok) typed ?_⟩
  intro q target subpath missing
  have total : FieldPath prog t ((path ++ q).map Step.field) target := by
    rw [List.map_append]
    exact declared.append subpath
  have blank : v.get ((path ++ q).map Step.field) = some .uninit := by
    rw [get_field_append, read, Option.bind_some, missing]
  exact initialized_noCoveredDescendant ready (prior.covered total blank)

end MojoGrimoire.Soundness
