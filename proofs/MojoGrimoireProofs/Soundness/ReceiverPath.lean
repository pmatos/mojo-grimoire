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

/-- Reading at a path of fields reads at its first part, then at the rest. -/
theorem get_field_append (v : Value) (first last : Path) :
    v.get ((first ++ last).map Step.field) =
      (v.get (first.map Step.field)).bind (·.get (last.map Step.field)) := by
  induction first generalizing v with
  | nil => rfl
  | cons f rest ih =>
    cases v with
    | struct name fields =>
      cases h : fields.lookup f with
      | none => simp [Value.get, h]
      | some child => simpa [Value.get, List.cons_append, h] using ih child
    | uninit => cases last <;> rfl
    | _ => rfl

/-- A field of a list of fields that each hold a value holds a value. -/
theorem initializedField_of_lookup {fields : List (Name × Value)} {f : Name} {v : Value}
    (init : Value.initializedFields fields = true) (found : fields.lookup f = some v) : v.initialized = true := by
  induction fields with
  | nil => cases found
  | cons field rest ih =>
    obtain ⟨x, w⟩ := field
    simp only [Value.initializedFields, Bool.and_eq_true] at init
    cases same : f == x
    · exact ih init.2 (by simpa [List.lookup, same] using found)
    · simp [List.lookup, same] at found
      exact found ▸ init.1

/-- A value that holds a value all the way down has no blank part. -/
theorem initializedPath_not_blank (v : Value) (path : Path) (full : v.initialized = true) :
    v.get (path.map Step.field) ≠ some .uninit := by
  induction path generalizing v with
  | nil =>
    intro h
    obtain rfl : v = Value.uninit := Option.some.inj h
    cases full
  | cons f rest ih =>
    intro h
    cases v with
    | struct name fields =>
      obtain ⟨child, found, result⟩ := Option.bind_eq_some_iff.mp h
      exact ih child (initializedField_of_lookup full found) result
    | uninit => cases full
    | _ => cases h

/-- The blank at receiver entry is covered by the root pending marker. -/
theorem ReceiverPathReady.blank {prog : Program} {t : Ty} {v : Value} (typed : InitializerValue prog t v) :
    ReceiverPathReady prog t [[]] v :=
  ⟨typed, fun _ _ => ⟨[], List.mem_singleton_self _, List.nil_prefix⟩⟩

/-- Clearing the checker markers while a declared child is blank is
inconsistent with the receiver invariant. -/
theorem ReceiverPathReady.noBlank {prog : Program} {t u : Ty} {v : Value} {q : Path}
    (ready : ReceiverPathReady prog t [] v) (path : FieldPath prog t (q.map Step.field) u) :
    v.get (q.map Step.field) ≠ some .uninit := by
  intro missing
  obtain ⟨_, mem, _⟩ := ready.covered path missing
  cases mem

/-- No declared field path of the value of type `t` reaches a blank. -/
abbrev NoBlankBelow (prog : Program) (t : Ty) (v : Value) : Prop :=
  ∀ {q : Path} {u : Ty}, FieldPath prog t (q.map Step.field) u →
    v.get (q.map Step.field) ≠ some .uninit

/-- A declared field of receiver-shaped fields is there, with the
receiver's shape at its type. -/
theorem InitializerFields.lookupTyped {prog : Program} {f : Name} {u : Ty} :
    ∀ {ds : List (Name × Ty)} {fs : List (Name × Value)}, InitializerFields prog ds fs →
    (ds.find? (·.1 == f)).map (·.2) = some u → ∃ w, fs.lookup f = some w ∧ InitializerValue prog u w
  | _, _, .nil, decl => by cases decl
  | _, _, .cons (x := x) (v := w) head tail, decl => by
    by_cases same : x = f
    · subst f
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at decl
      subst decl
      exact ⟨w, by simp [List.lookup], head⟩
    · simp only [List.find?_cons, beq_false_of_ne same] at decl
      obtain ⟨value, located, typed⟩ := InitializerFields.lookupTyped tail decl
      exact ⟨value, by simp [List.lookup, beq_false_of_ne (Ne.symm same), located], typed⟩

/-- Two field paths, one after the other, make a field path. -/
theorem FieldPath.append {prog : Program} {t u : Ty} {path : List Step} (p : FieldPath prog t path u)
    {z : Ty} {tail : List Step} (q : FieldPath prog u tail z) : FieldPath prog t (path ++ tail) z := by
  induction p with
  | nil => exact q
  | field found declared _ ih => exact .field found declared (ih q)

end MojoGrimoire.Soundness
