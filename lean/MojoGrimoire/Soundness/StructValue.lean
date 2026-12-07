import MojoGrimoire.Soundness.ScalarOperand

/-!
The whole values of the struct fragment: an `Int`, a `Bool`, or a struct
of the program with each of its declared fields, in order, holding a whole
value of the field's type. A whole value can be read, holds something, and
is destroyed without changing the store when no struct of the program has
a destructor: the interpreter destroys a struct with no `__deinit__` by
destroying its fields in order. A path of fields of a struct type leads to
a whole value of the type it reaches.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- No struct of the program has a `__deinit__`. -/
def NoDeinit (prog : Program) : Prop := ∀ sd ∈ prog.structs, sd.deinit = none

mutual
/-- A whole value of the type `t`: a scalar of a scalar type, or a struct
of the program with its declared fields, each whole. -/
inductive WholeValue (prog : Program) : Ty → Value → Prop where
  | scalar {t v} (typed : ScalarValue t v) : WholeValue prog t v
  | struct {s sd fs} (found : findStruct prog s = some sd) (fields : WholeFields prog sd.fields fs) :
      WholeValue prog (.struct s) (.struct s fs)

/-- The fields `fs` of a value follow the declared fields `ds`: the same
names in the same order, each holding a whole value of its declared type. -/
inductive WholeFields (prog : Program) : List (Name × Ty) → List (Name × Value) → Prop where
  | nil : WholeFields prog [] []
  | cons {x t v ds fs} (head : WholeValue prog t v) (tail : WholeFields prog ds fs) :
      WholeFields prog ((x, t) :: ds) ((x, v) :: fs)
end

mutual
/-- A whole value holds something. -/
theorem WholeValue.notEmpty {prog : Program} : {t : Ty} → {v : Value} → WholeValue prog t v →
    v.empty = false
  | _, _, .scalar typed => by cases typed <;> rfl
  | _, _, .struct (fs := []) _ _ => rfl
  | _, _, .struct (fs := _ :: _) _ fields => by
    simp only [Value.empty, List.isEmpty_cons, Bool.not_false, Bool.true_and]
    exact WholeFields.notEmpty fields (by simp)

/-- Fields that are not none hold something. -/
theorem WholeFields.notEmpty {prog : Program} : {ds : List (Name × Ty)} → {fs : List (Name × Value)} →
    WholeFields prog ds fs → fs ≠ [] → Value.emptyFields fs = false
  | _, _, .nil, ne => absurd rfl ne
  | _, _, .cons head _, _ => by simp [Value.emptyFields, WholeValue.notEmpty head]
end

mutual
/-- A whole value can be read all the way down. -/
theorem WholeValue.initialized {prog : Program} : {t : Ty} → {v : Value} → WholeValue prog t v →
    v.initialized = true
  | _, _, .scalar typed => by cases typed <;> rfl
  | _, _, .struct _ fields => by simpa [Value.initialized] using WholeFields.initialized fields

/-- Whole fields can be read all the way down. -/
theorem WholeFields.initialized {prog : Program} : {ds : List (Name × Ty)} → {fs : List (Name × Value)} →
    WholeFields prog ds fs → Value.initializedFields fs = true
  | _, _, .nil => rfl
  | _, _, .cons head tail => by
    simp [Value.initializedFields, WholeValue.initialized head, WholeFields.initialized tail]
end

/-- A whole value of a scalar type is a scalar. -/
theorem WholeValue.toScalar {prog : Program} {t : Ty} {v : Value} (h : WholeValue prog t v)
    (scalar : t = .int ∨ t = .bool) : ScalarValue t v := by
  cases h with
  | scalar typed => exact typed
  | struct => rcases scalar with h | h <;> cases h

/-- The struct a program finds is one of its structs, under the name it was
found by. -/
theorem findStruct_mem {prog : Program} {s : Name} {sd : StructDecl} (found : findStruct prog s = some sd) :
    sd ∈ prog.structs ∧ sd.name = s := by
  have mem := List.mem_of_find?_eq_some found
  have name := List.find?_some found
  exact ⟨mem, by simpa using name⟩

mutual
/-- Destroying a whole value of a program none of whose structs has a
destructor changes nothing, and may exhaust the fuel or the depth. -/
theorem destroyWhole {prog : Program} (noDeinit : NoDeinit prog) : {t : Ty} → {v : Value} →
    WholeValue prog t v → (fuel : Nat) → (m : Machine) → ReadOnly (destroy prog fuel v) m ()
  | _, _, .scalar typed, fuel, m => destroyScalar typed prog fuel m
  | _, _, .struct found fields, 0, m => ReadOnly.out _ _
  | _, _, .struct (fs := fs) found fields, n + 1, m => by
    have h := WholeValue.struct found fields
    have empty := h.notEmpty
    have init := h.initialized
    have deinit := noDeinit _ (findStruct_mem found).1
    simp only [destroy, empty, Bool.false_eq_true, ite_false]
    refine ReadOnly.nested 3 ?_
    simp only [init, found, deinit, ↓reduceIte]
    exact destroyFields noDeinit fields n m

/-- Destroying whole fields, one by one, changes nothing. -/
theorem destroyFields {prog : Program} (noDeinit : NoDeinit prog) : {ds : List (Name × Ty)} →
    {fs : List (Name × Value)} → WholeFields prog ds fs → (fuel : Nat) → (m : Machine) →
    ReadOnly (fs.forM fun x => destroy prog fuel x.2) m ()
  | _, _, .nil, _, m => ReadOnly.pure () m
  | _, _, .cons head tail, fuel, m => by
    rw [List.forM]
    exact (destroyWhole noDeinit head fuel m).bind (destroyFields noDeinit tail fuel m)
end

/-- The field `f` of whole fields that follow the declared fields `ds`
holds a whole value of the type that `ds` declares for it. -/
theorem WholeFields.lookup {prog : Program} {f : Name} {t : Ty} : {ds : List (Name × Ty)} →
    {fs : List (Name × Value)} → WholeFields prog ds fs → (ds.find? (·.1 == f)).map (·.2) = some t →
    ∃ w, fs.lookup f = some w ∧ WholeValue prog t w
  | _, _, .nil, declared => by simp at declared
  | _, _, .cons (x := x) (v := v) head tail, declared => by
    by_cases eq : x = f
    · subst eq
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at declared
      subst declared
      exact ⟨v, by simp [List.lookup], head⟩
    · have ne : (x == f) = false := beq_false_of_ne eq
      have ne' : (f == x) = false := beq_false_of_ne (Ne.symm eq)
      simp only [List.find?_cons, ne] at declared
      obtain ⟨w, found, typed⟩ := WholeFields.lookup tail declared
      exact ⟨w, by simp [List.lookup, ne', found], typed⟩

/-- The types a path of fields leads to from the type `t`: each field is
one of its struct's declared fields, and the path ends at the type `u`. -/
inductive FieldPath (prog : Program) : Ty → List Step → Ty → Prop where
  | nil {t} : FieldPath prog t [] t
  | field {s sd f t u rest} (found : findStruct prog s = some sd) (declared : fieldTy sd f = some t)
      (tail : FieldPath prog t rest u) : FieldPath prog (.struct s) (.field f :: rest) u

/-- Following a path of fields from a whole value reaches a whole value of
the type the path leads to. -/
theorem WholeValue.get {prog : Program} {t u : Ty} {path : List Step} (typed : FieldPath prog t path u) :
    {v : Value} → WholeValue prog t v → ∃ w, v.get path = some w ∧ WholeValue prog u w := by
  induction typed with
  | nil => intro v h; exact ⟨v, rfl, h⟩
  | @field s sd f t u rest found declared tail ih =>
    intro v h
    cases h with
    | scalar typed => cases typed
    | struct found' fields =>
      rw [found] at found'
      cases found'
      obtain ⟨w, look, whole⟩ := fields.lookup declared
      obtain ⟨w', get, whole'⟩ := ih whole
      exact ⟨w', by simp [Value.get, look, get], whole'⟩

/-- Reading a part of a value along a path, then along another, reads it
along both. -/
theorem Value.get_append (v : Value) (p q : List Step) : v.get (p ++ q) = (v.get p).bind (·.get q) := by
  induction p generalizing v with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | field f =>
      cases v <;> simp [Value.get, ih, Option.bind_assoc]
      rcases q with _ | ⟨_ | _, _⟩ <;> rfl
    | elem i =>
      cases v <;> simp [Value.get, ih, Option.bind_assoc]
      rcases q with _ | ⟨_ | _, _⟩ <;> rfl

end MojoGrimoire.Soundness
