import MojoGrimoireProofs.Check.InitializerCases
import MojoGrimoireProofs.Soundness.DestroyPart
import MojoGrimoireProofs.Soundness.ScalarBind
import MojoGrimoireProofs.Soundness.ReceiverShape

/-!
The receiver of an initializer while it is built. A partly initialized
struct holds its declared field slots, with the same names and types. A
blank struct with fields owns all of those slots, including the slots of
nested structs with fields. An uninitialized scalar or a struct with no
fields has no field slot of its own.

The blank `out self` that a construction allocates has this shape
(`allocateInitializer_of_check`), binding it to `self` changes nothing in
the store (`bindOutReceiver`), and writing a whole value at a declared
field path keeps the shape and spares every other part
(`InitializerValue.writeField_of_check`).

`ReceiverShape` defines the common layout. `ReceiverPath` relates the
layout after a write to the paths that remain uninitialized.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Filling a declared slot of an initializer takes a safe interpreter
step, preserves the type of the cell under construction, and spares all
parts outside the reference being written. -/
theorem InitializerValue.writeField {prog : Program} {m : Machine} {r : Ref} {t u : Ty}
    {v w : Value} (building : InitializerValue prog t v) (whole : WholeValue prog u w)
    (slot : m.store[r.loc]? = some v) (path : FieldPath prog t r.path u)
    (distinct : ∀ sd ∈ prog.structs, (sd.fields.map Prod.fst).Nodup) :
    Executes (writeRef r w) m (fun _ store =>
      partAt store r = some w ∧
        (∃ next, store[r.loc]? = some next ∧ InitializerValue prog t next) ∧
          Spares [r] m.store store) := by
  obtain ⟨v', set, result⟩ := InitializerValue.setField path distinct building whole
  have lt := (getElem?_eq_some_iff.mp slot).choose
  intro depth
  rw [writeRun (m := {m with depth}) slot set]
  refine ⟨rfl, ?_, ⟨v', by simp [lt], result⟩, by simp, fun q _ old away => ?_⟩
  · simp [partAt, lt, get_set w r.path set]
  · obtain ⟨c, cell, inner⟩ := Option.bind_eq_some_iff.mp old
    by_cases same : r.loc = q.loc
    · have paths := (away r (.head _)).resolve_left (fun ne => ne same)
      rw [← same, slot] at cell
      cases cell
      simp [partAt, ← same, lt, get_set_apart w r.path q.path paths set, inner]
    · simp [partAt, Array.getElem?_setIfInBounds_ne same, cell, inner]

/-- The allocated blank receiver of any accepted program has the declared
field layout and its own fresh cell. -/
theorem allocateInitializer_of_check {prog : Program} {sd : StructDecl} {fuel : Nat} {m : Machine}
    (ok : checkProgram prog = .ok ()) (found : Check.Declares prog sd.name sd) :
    Executes (do alloc (← emptyStruct prog fuel sd)) m (fun r store =>
      r = ⟨m.store.size, []⟩ ∧ Spares [] m.store store ∧
        ∃ v, store[r.loc]? = some v ∧ InitializerValue prog (.struct sd.name) v ∧
          v.empty = !sd.fields.isEmpty) :=
  allocateInitializer found fun _ member _ _ field => declaredFieldStruct_of_check ok member field

/-- Filling a declared receiver field in an accepted program writes exactly
that part and preserves the receiver's type under construction. -/
theorem InitializerValue.writeField_of_check {prog : Program} {m : Machine} {r : Ref} {t u : Ty}
    {v w : Value} (ok : checkProgram prog = .ok ()) (building : InitializerValue prog t v)
    (whole : WholeValue prog u w) (slot : m.store[r.loc]? = some v) (path : FieldPath prog t r.path u) :
    Executes (writeRef r w) m (fun _ store =>
      partAt store r = some w ∧
        (∃ next, store[r.loc]? = some next ∧ InitializerValue prog t next) ∧
          Spares [r] m.store store) :=
  building.writeField whole slot path (acceptedFieldsDistinct ok)

end MojoGrimoire.Soundness
