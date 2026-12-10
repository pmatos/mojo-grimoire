import MojoGrimoire.Check.InitializerPaths
import MojoGrimoire.Check.ElaborationReceiverExit
import MojoGrimoire.Soundness.InitializerValue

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

The facts are about the receiver's value and parts, not about the
statements that change them; they do not assume a body without
`return e`. They cover only writes of whole values. A statement that
leaves a blank in the receiver is not covered yet: the drop of the old
`self` that `initReturns` runs before it assigns `e`, and a move out of
`self` or of one of its fields. The body of an initializer, step 2b of
#34 (`34-2b-body`), carries `ReceiverPathReady` through each statement in
the shared proof and needs a lemma for those blanks.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A field path of a type names declared fields all the way down. -/
theorem FieldPath.declaredNames {prog : Program} {t u : Ty} {path : Path}
    (typed : FieldPath prog t (path.map Step.field) u) : DeclaredPath prog t path := by
  induction path generalizing t with
  | nil => trivial
  | cons f rest ih =>
    cases typed with
    | field found field tail =>
      refine ⟨fieldName_of_typedField found field, ?_⟩
      rw [partTy_single_field found field]
      exact ih tail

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
    | int _ | intLit _ | bool _ | none | list _ => rfl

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
    | int _ | intLit _ | bool _ | none | list _ => cases h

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

/-- Every blank slot at a declared field path is covered by one of the
checker's uninitialized markers, which can name the slot or an ancestor.
The runtime value under construction retains its typed field layout. -/
structure ReceiverPathReady (prog : Program) (t : Ty) (pending : List Path) (v : Value) : Prop where
  typed : InitializerValue prog t v
  covered : ∀ {q : Path} {u : Ty}, FieldPath prog t (q.map Step.field) u →
    v.get (q.map Step.field) = some .uninit → ∃ p ∈ pending, p <+: q

/-- The blank at receiver entry is covered by the root pending marker. -/
theorem ReceiverPathReady.blank {prog : Program} {t : Ty} {v : Value} (typed : InitializerValue prog t v) :
    ReceiverPathReady prog t [[]] v :=
  ⟨typed, fun _ _ => ⟨[], List.mem_singleton_self _, List.nil_prefix⟩⟩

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

mutual
/-- A receiver-shaped value with no blank at a declared path is whole. -/
theorem InitializerValue.whole_of_noBlank {prog : Program}
    (distinct : ∀ sd ∈ prog.structs, (sd.fields.map Prod.fst).Nodup) : ∀ {t : Ty} {v : Value},
    InitializerValue prog t v → NoBlankBelow prog t v → WholeValue prog t v
  | _, _, .uninit _, ready | _, _, .emptyStruct _ _, ready =>
    (ready (q := []) .nil rfl).elim
  | _, _, .scalar typed, _ => .scalar typed
  | _, _, .struct found fields, ready => by
    refine .struct found (InitializerFields.whole_of_noBlank distinct fields (distinct _ (findStruct_some found).1) ?_)
    intro f u w declared lookup path target tail blank
    have nested : FieldPath prog (.struct _) ((f :: path).map Step.field) target :=
      .field found (fieldTy_some.mpr declared) tail
    exact ready nested (by simp [Value.get, lookup, blank])

/-- Receiver-shaped fields with no blank at a declared path are whole. -/
theorem InitializerFields.whole_of_noBlank {prog : Program}
    (distinct : ∀ sd ∈ prog.structs, (sd.fields.map Prod.fst).Nodup) :
    ∀ {ds : List (Name × Ty)} {fs : List (Name × Value)}, InitializerFields prog ds fs →
    (ds.map Prod.fst).Nodup →
    (∀ {f u w}, (ds.find? (·.1 == f)).map (·.2) = some u → fs.lookup f = some w → NoBlankBelow prog u w) →
    WholeFields prog ds fs
  | _, _, .nil, _, _ => .nil
  | _, _, .cons (x := x) (t := t) (v := v) head tail, names, ready => by
    have one : NoBlankBelow prog t v := ready (f := x) (by simp) (by simp [List.lookup])
    obtain ⟨fresh, namesTail⟩ := List.nodup_cons.mp names
    refine .cons (InitializerValue.whole_of_noBlank distinct head one)
      (InitializerFields.whole_of_noBlank distinct tail namesTail ?_)
    intro f u w declared lookup
    have ne : x ≠ f := fun eq => fresh (eq ▸ Check.fieldName_of_declared declared)
    intro q target typed
    exact ready (f := f) (by simpa only [List.find?_cons, beq_false_of_ne ne] using declared)
      (by simpa [List.lookup, beq_false_of_ne (Ne.symm ne)] using lookup) typed
end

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

/-- Following a field path of the receiver's shape reaches a value of
that shape at the path's type. -/
theorem InitializerValue.getField {prog : Program} {t u : Ty} {path : List Step}
    (pathTyped : FieldPath prog t path u) : ∀ {v}, InitializerValue prog t v →
      ∃ w, v.get path = some w ∧ InitializerValue prog u w := by
  induction pathTyped with
  | nil => intro v typed; exact ⟨v, rfl, typed⟩
  | @field s sd f t u rest found declared pathTyped ih =>
    intro v typed
    cases typed with
    | uninit leaf => exact absurd rfl (leaf s)
    | emptyStruct lookup empty =>
      rw [found] at lookup
      cases lookup
      have impossible := fieldTy_some.mp declared
      simp [empty] at impossible
    | scalar scalar => cases scalar
    | struct lookup fields =>
      rw [found] at lookup
      cases lookup
      obtain ⟨w, located, subTyped⟩ := fields.lookupTyped (fieldTy_some.mp declared)
      obtain ⟨part, value, partTyped⟩ := ih subTyped
      exact ⟨part, by simp [Value.get, located, value], partTyped⟩

/-- Two field paths, one after the other, make a field path. -/
theorem FieldPath.append {prog : Program} {t u : Ty} {path : List Step} (p : FieldPath prog t path u)
    {z : Ty} {tail : List Step} (q : FieldPath prog u tail z) : FieldPath prog t (path ++ tail) z := by
  induction p with
  | nil => exact q
  | field found declared _ ih => exact .field found declared (ih q)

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
