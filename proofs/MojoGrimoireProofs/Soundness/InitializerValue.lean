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

mutual
/-- A whole value can fill an initializer slot at the same type. -/
theorem WholeValue.initializerValue {prog : Program} : {t : Ty} → {v : Value} →
    WholeValue prog t v → InitializerValue prog t v
  | _, _, .scalar typed => .scalar typed
  | _, _, .struct found fields => .struct found (WholeFields.initializerFields fields)

/-- A list of whole fields can fill the fields of an initializer slot. -/
theorem WholeFields.initializerFields {prog : Program} : {ds : List (Name × Ty)} →
    {fs : List (Name × Value)} → WholeFields prog ds fs → InitializerFields prog ds fs
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (WholeValue.initializerValue head) (WholeFields.initializerFields tail)
end

/-- The declared names of the fields under construction, in order. -/
theorem InitializerFields.names {prog : Program} : {ds : List (Name × Ty)} →
    {fs : List (Name × Value)} → InitializerFields prog ds fs → fs.map Prod.fst = ds.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons _ tail => congrArg (List.cons _) (InitializerFields.names tail)

/-- Replacing a field that is not there leaves the fields as they are. -/
theorem preserveOtherFields (fs : List (Name × Value)) {f : Name}
    (fresh : f ∉ fs.map Prod.fst) (w : Value) :
    (fs.map fun (g, u) => if g == f then (g, w) else (g, u)) = fs := by
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id fs)
  rintro ⟨g, u⟩ mem
  have ne : g ≠ f := fun eq => fresh (eq ▸ List.mem_map.mpr ⟨(g, u), mem, rfl⟩)
  simp [beq_false_of_ne ne]

/-- Changing a known field of the initializer keeps the same ordered,
typed fields when the replacement has the field's type. -/
theorem InitializerFields.modify {prog : Program} {f : Name} {u : Ty} {change : Value → Option Value}
    (update : ∀ old, InitializerValue prog u old → ∃ w, change old = some w ∧ InitializerValue prog u w) :
    {ds : List (Name × Ty)} → {fs : List (Name × Value)} → InitializerFields prog ds fs →
    (ds.find? (·.1 == f)).map (·.2) = some u → (ds.map Prod.fst).Nodup →
    ∃ old w, fs.lookup f = some old ∧ change old = some w ∧
      InitializerFields prog ds (fs.map fun (g, v) => if g == f then (g, w) else (g, v))
  | _, _, .nil, declared, _ => by simp at declared
  | _, _, .cons (x := x) (v := v) (fs := fs) head tail, declared, distinct => by
    simp only [List.map_cons, List.nodup_cons] at distinct
    by_cases same : x = f
    · subst same
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at declared
      subst declared
      obtain ⟨w, changed, newHead⟩ := update v head
      have fresh : x ∉ fs.map Prod.fst := tail.names ▸ distinct.1
      refine ⟨v, w, by simp [List.lookup], changed, ?_⟩
      simp only [List.map_cons, beq_self_eq_true, ite_true, preserveOtherFields fs fresh w]
      exact .cons newHead tail
    · simp only [List.find?_cons, beq_false_of_ne same] at declared
      obtain ⟨old, w, look, changed, fields⟩ :=
        InitializerFields.modify update tail declared distinct.2
      refine ⟨old, w, by simp [List.lookup, beq_false_of_ne (Ne.symm same), look], changed, ?_⟩
      simp only [List.map_cons, beq_false_of_ne same, Bool.false_eq_true, ite_false]
      exact .cons head fields

/-- A declared field path in a partially initialized value has storage
even when the final slot is empty. Writing a whole value of the path's
type keeps the surrounding value suitable for initialization. -/
theorem InitializerValue.setField {prog : Program} {t u : Ty} {path : List Step}
    (typed : FieldPath prog t path u)
    (distinct : ∀ sd ∈ prog.structs, sd.name.endsWith "}" = false → (sd.fields.map Prod.fst).Nodup) :
    ∀ {v w}, InitializerValue prog t v → WholeValue prog u w →
      ∃ v', v.put path w = some v' ∧ InitializerValue prog t v' := by
  induction typed with
  | nil =>
    intro v w _ whole
    exact ⟨w, rfl, whole.initializerValue⟩
  | @field s sd f t u rest found declared typed ih =>
    intro v w building whole
    cases building with
    | uninit leaf => exact absurd rfl (leaf s)
    | emptyStruct found' empty =>
      cases found.unique found'
      simp [declaredTy, empty] at declared
    | scalar scalar => cases scalar
    | struct found' fields =>
      cases found.unique found'
      obtain ⟨old, updated, lookup, updatedField, updatedFields⟩ :=
        InitializerFields.modify (fun _ field => ih field whole) fields
          (declaredTy_some.mp declared).1 (distinct sd found.mem (found.name ▸ found.2))
      refine ⟨_, ?_, .struct found updatedFields⟩
      simp only [Value.put, lookup]
      change (old.put rest w).bind _ = _
      rw [updatedField]
      rfl

/-- Filling a declared slot of an initializer takes a safe interpreter
step, preserves the type of the cell under construction, and spares all
parts outside the reference being written. -/
theorem InitializerValue.writeField {prog : Program} {m : Machine} {r : Ref} {t u : Ty}
    {v w : Value} (building : InitializerValue prog t v) (whole : WholeValue prog u w)
    (slot : m.store[r.loc]? = some v) (path : FieldPath prog t r.path u)
    (distinct : ∀ sd ∈ prog.structs, sd.name.endsWith "}" = false → (sd.fields.map Prod.fst).Nodup) :
    Executes (writeRef r w) m (fun _ store =>
      partAt store r = some w ∧
        (∃ next, store[r.loc]? = some next ∧ InitializerValue prog t next) ∧
          Spares [r] m.store store) := by
  obtain ⟨v', set, result⟩ := InitializerValue.setField path distinct building whole
  have lt := (getElem?_eq_some_iff.mp slot).choose
  intro depth writable
  rw [runLift, writeRun (m := {m with depth, deferred := []}) slot set writable]
  refine ⟨⟨rfl, rfl, writable⟩, ?_, ⟨v', by simp [lt], result⟩, by simp, fun q _ old away => ?_⟩
  · simp [partAt, lt, get_set w r.path path.only set]
  · obtain ⟨c, cell, inner⟩ := Option.bind_eq_some_iff.mp old
    by_cases same : r.loc = q.loc
    · have paths := (away r (.head _)).resolve_left (fun ne => ne same)
      rw [← same, slot] at cell
      cases cell
      simp [partAt, ← same, lt, get_set_apart w r.path q.path path.only paths set, inner]
    · simp [partAt, Array.getElem?_setIfInBounds_ne same, cell, inner]

/-- Making the blank of the type `t` leaves the store as it is and gives
a blank value of the receiver's shape. -/
abbrev BlankExecution (prog : Program) (fuel : Nat) (t : Ty) : Prop :=
  ∀ m : Machine, Executes (blankOf prog fuel t) m (fun v store =>
    InitializerValue prog t v ∧ v.empty = true ∧ store = m.store)

/-- Making the blanks of the declared fields `ds`, each of whose types
makes a blank (`BlankExecution`), gives blank fields of that shape. -/
theorem initializeBlankFields {prog : Program} {fuel : Nat} :
    ∀ (ds : List (Name × Ty)), (∀ f t, (f, t) ∈ ds → BlankExecution prog fuel t) →
    ∀ m : Machine, Executes (ds.mapM fun (f, t) => do pure (f, ← blankOf prog fuel t)) m
      (fun fs store => InitializerFields prog ds fs ∧ Value.emptyFields fs = true ∧ store = m.store)
  | [], _, _ => Executes.pure ⟨.nil, rfl, rfl⟩
  | (f, t) :: ds, blank, m => by
    rw [List.mapM_cons]
    apply Executes.bind (Executes.bind (blank f t (.head _) m) fun w m' hw =>
      Executes.pure (post := fun (p : Name × Value) store =>
        p.1 = f ∧ InitializerValue prog t p.2 ∧ p.2.empty = true ∧ store = m.store)
        ⟨rfl, hw.1, hw.2.1, hw.2.2⟩)
    intro field next head
    apply Executes.bind (initializeBlankFields ds (fun g u mem => blank g u (.tail _ mem)) next)
    intro fs _ tail
    rcases field with ⟨g, w⟩
    obtain ⟨rfl, typed, empty, store⟩ := head
    exact Executes.pure ⟨.cons typed tail.1, by simp [Value.emptyFields, empty, tail.2.1],
      tail.2.2.trans store⟩

/-- When every field of a struct type names a struct of the program, the
blank of any type whose struct is declared has the receiver's shape. -/
theorem blankOfInitializer {prog : Program}
    (known : ∀ sd ∈ prog.structs, ∀ f s, (f, .struct s) ∈ sd.fields → ∃ d, Check.Declares prog s d) :
    ∀ fuel t, (∀ s, t = .struct s → ∃ sd, Check.Declares prog s sd) → BlankExecution prog fuel t
  | 0, _, _, m => Executes.out m _
  | fuel + 1, .struct s, found, m => by
    obtain ⟨sd, lookup⟩ := found s rfl
    simp only [blankOf, dataStruct_found lookup.found]
    cases fields : sd.fields with
    | nil =>
      exact Executes.pure ⟨.emptyStruct lookup fields, rfl, rfl⟩
    | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      simp only [lift_bind, lift_mapM, lift_pure]
      apply Executes.bind (initializeBlankFields _ (fuel := fuel) (prog := prog) (fun f t mem =>
        blankOfInitializer known fuel t (fun name eq => known sd lookup.mem f name
          (by simpa only [fields, eq] using mem))) m)
      intro fs _ result
      rw [heldStruct_own lookup.2]
      have nonempty : fs.isEmpty = false := by cases result.1; rfl
      refine Executes.pure ⟨.struct lookup ?_, ?_, result.2.2⟩
      · simpa only [fields] using result.1
      · simp [Value.empty, nonempty, result.2.1]
  | _ + 1, .num _, _, _ | _ + 1, .bool, _, _ | _ + 1, .str _, _, _ | _ + 1, .string, _, _
  | _ + 1, .noneType, _, _ | _ + 1, .unknown, _, _ | _ + 1, .list _, _, _ | _ + 1, .listIter _ _, _, _
  | _ + 1, .array _ _, _, _ | _ + 1, .fn _ _ _, _, _ =>
    Executes.pure ⟨.uninit (by intro s h; cases h), rfl, rfl⟩

/-- Fields of the receiver's shape are empty exactly when their
declarations are. -/
theorem InitializerFields.sameEmpty {prog : Program} {ds : List (Name × Ty)}
    {fs : List (Name × Value)} (fields : InitializerFields prog ds fs) : fs.isEmpty = ds.isEmpty := by
  cases fields <;> rfl

/-- An initializer's blank `self` has the storage for all its declared
fields. A declaration with no fields starts as a complete empty struct. -/
theorem emptyStructInitializer {prog : Program} {sd : StructDecl} {fuel : Nat} {m : Machine}
    (found : Check.Declares prog sd.name sd)
    (known : ∀ d ∈ prog.structs, ∀ f s, (f, .struct s) ∈ d.fields → ∃ d', Check.Declares prog s d') :
    Executes (emptyStruct prog fuel sd) m (fun v store =>
      InitializerValue prog (.struct sd.name) v ∧
        v.empty = !sd.fields.isEmpty ∧ store = m.store) := by
  unfold emptyStruct
  simp only [lift_bind, lift_mapM, lift_pure]
  apply Executes.bind (initializeBlankFields sd.fields (fuel := fuel) (prog := prog) (fun f t mem =>
    blankOfInitializer known fuel t (fun name eq => known sd found.mem f name
      (by simpa only [eq] using mem))) m)
  intro fs _ result
  exact Executes.pure ⟨.struct found result.1, by simp [Value.empty, result.1.sameEmpty, result.2.1], result.2.2⟩

/-- Allocating the blank `out self` cell gives a fresh root reference and
leaves every preexisting cell and field unchanged. The receiver holds
nothing unless its struct has no fields. -/
theorem allocateInitializer {prog : Program} {sd : StructDecl} {fuel : Nat} {m : Machine}
    (found : Check.Declares prog sd.name sd)
    (known : ∀ d ∈ prog.structs, ∀ f s, (f, .struct s) ∈ d.fields → ∃ d', Check.Declares prog s d') :
    Executes (do alloc (← emptyStruct prog fuel sd)) m (fun r store =>
      r = ⟨m.store.size, []⟩ ∧ Spares [] m.store store ∧
        ∃ v, store[r.loc]? = some v ∧ InitializerValue prog (.struct sd.name) v ∧
          v.empty = !sd.fields.isEmpty) := by
  apply Executes.bind (emptyStructInitializer found known)
  intro v next ⟨typed, empty, state⟩
  apply (allocRoot v next).weaken
  rintro r _ ⟨rfl, rfl⟩
  rw [state]
  exact ⟨rfl, Spares.push m.store v, v, by simp, typed, empty⟩

/-- The allocated blank receiver of a program of plain structs has the declared
field layout and its own fresh cell. -/
theorem allocateInitializer_of_check {prog : Program} {sd : StructDecl} {fuel : Nat} {m : Machine}
    (structs : PlainStructs prog) (found : Check.Declares prog sd.name sd) :
    Executes (do alloc (← emptyStruct prog fuel sd)) m (fun r store =>
      r = ⟨m.store.size, []⟩ ∧ Spares [] m.store store ∧
        ∃ v, store[r.loc]? = some v ∧ InitializerValue prog (.struct sd.name) v ∧
          v.empty = !sd.fields.isEmpty) :=
  allocateInitializer found fun _ member _ _ field => structs.declaredField member field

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

/-- After binding the other parameters, an `out self` parameter binds the
same reference as a non-owned receiver. Binding it needs no initialized
value and adds no change to the store. -/
theorem bindOutReceiver {prog : Program} {fuel : Nat} {s : Name} {r : Ref} {params : List Param}
    {args : List Arg} {m : Machine} {post : Env → Array Value → Prop}
    (tail : Executes (bindParams prog fuel params args) m post) :
    Executes (bindParams prog fuel (⟨.out, "self", .struct s⟩ :: params) (.place r :: args)) m
      (fun env store => ∃ rest, env = ("self", ⟨r, false, .struct s, false, some .out⟩) :: rest ∧ post rest store) := by
  rw [bindParams]
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    pure_bind]
  apply tail.bind
  intro rest next bound
  exact Executes.pure ⟨rest, rfl, bound⟩

mutual
/-- Clearing a nested struct retains the slots for its fields. A struct
with no fields becomes a single uninitialized leaf. -/
theorem InitializerValue.blank {prog : Program} : {t : Ty} → {v : Value} → InitializerValue prog t v →
    InitializerValue prog t v.blank
  | _, _, .uninit leaf => .uninit leaf
  | _, _, .emptyStruct found empty => .emptyStruct found empty
  | _, _, .scalar typed => by cases typed <;> exact .uninit (by simp)
  | _, _, .struct (fs := []) found fields => by
    exact .emptyStruct found (by simpa using fields.names.symm)
  | _, _, .struct (fs := _ :: _) found fields => .struct found (InitializerFields.blank fields)

/-- A cleared field list has the same declared names and types. -/
theorem InitializerFields.blank {prog : Program} : {ds : List (Name × Ty)} → {fs : List (Name × Value)} →
    InitializerFields prog ds fs → InitializerFields prog ds (Value.blankFields fs)
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (InitializerValue.blank head) (InitializerFields.blank tail)
end

end MojoGrimoire.Soundness
