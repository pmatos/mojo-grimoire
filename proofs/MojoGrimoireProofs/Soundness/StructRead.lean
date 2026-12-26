import MojoGrimoireProofs.Soundness.StructValue
import MojoGrimoireProofs.Soundness.ScalarStore
import MojoGrimoireProofs.Soundness.ReadOnly

/-!
Reading a field of a struct parameter or a constructing receiver, and destroying the temporary that
a call made for a construction passed to a `read` parameter. A place
`x.f.g` follows the path of `x` in its cell and then the fields `[f, g]`.
Destroying a whole value in a program without destructors destroys its
fields in order and changes nothing. Destroying a temporary that holds a
whole value leaves its blank in the cell and changes nothing else.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The variable a place of fields starts from, and the path of its fields:
`x.f.g` gives `x` and `[f, g]`. Any other place gives none, and so does a
place that goes through an element of a tuple, `x[0]`. -/
def fieldSteps : Place → Option (Name × List Step)
  | .var x => some (x, [])
  | .field q f => if isElementField f then none else (fieldSteps q).map fun (x, steps) => (x, steps ++ [.field f])
  | _ => none

/-- A path to a field is a path to the place it is in and one step more. -/
theorem fieldSteps_field {q : Place} {f : Name} {r : Name × List Step} (h : fieldSteps (.field q f) = some r) :
    ∃ a, fieldSteps q = some a ∧ (a.1, a.2 ++ [.field f]) = r := by
  simp only [fieldSteps] at h
  split at h
  · cases h
  · exact Option.map_eq_some_iff.mp h

/-- No field of a path is an element of a tuple. -/
theorem fieldSteps_named {q : Place} {f : Name} {r : Name × List Step} (h : fieldSteps (.field q f) = some r) :
    isElementField f = false := by
  simp only [fieldSteps] at h
  split at h
  · cases h
  · exact Bool.eq_false_iff.mpr ‹_›

/-- A path of fields that leads somewhere splits at any of its steps. -/
theorem FieldPath.split {prog : Program} {t u : Ty} {before after : List Step}
    (path : FieldPath prog t (before ++ after) u) :
    ∃ mid, FieldPath prog t before mid ∧ FieldPath prog mid after u := by
  induction before generalizing t with
  | nil => exact ⟨t, .nil, path⟩
  | cons step rest ih =>
    cases path with
    | field found declared tail =>
      obtain ⟨mid, first, last⟩ := ih tail
      exact ⟨mid, .field found declared first, last⟩

/-- The type that the interpreter gives a place of fields, if it gives one, is that which the path of its
fields leads to. -/
theorem interpTy_fields {prog : Program} {env : Env} {x : Name} {b : Binding} (lookup : env.lookup x = some b) :
    ∀ (p : Place) (steps : List Step) (u : Ty), fieldSteps p = some (x, steps) → FieldPath prog b.ty steps u →
      ∀ {t : Ty}, Interp.placeTy prog env p = some t → t = u
  | .var y, steps, u, h, path, t, typed => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Interp.placeTy, lookup, Option.map_some, Option.some.injEq] at typed
    generalize b.ty = t at path typed
    cases path
    exact typed.symm
  | .field q f, steps, u, h, path, t, typed => by
    replace h := fieldSteps_field h
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := h
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨mid, first, last⟩ := path.split
    cases last with
    | field found declared tail =>
      cases tail
      obtain ⟨w, inside, field⟩ := Option.bind_eq_some_iff.mp typed
      rw [interpTy_fields lookup q inner _ hq first inside] at field
      cases ok : fieldOf prog (.struct _) f with
      | error => rw [ok] at field; cases field
      | ok => rw [ok] at field; cases field; exact fieldOf_found found.found (fieldTy_declared declared) (declaredTy_some.mp declared).2 ok
  | .index .., _, _, h, _, _, _ | .transferred _, _, _, h, _, _, _ | .deref .., _, _, h, _, _, _ => by simp [fieldSteps] at h

/-- One step of evaluating a place of fields: it gives a reference to its
variable's cell, with the field steps after the variable's path, and
changes nothing. -/
theorem fieldsPart {prog : Program} {env : Env} {x : Name} {b : Binding} (lookup : env.lookup x = some b)
    (m : Machine) : ∀ (p : Place) (steps : List Step) (u : Ty) (fuel : Nat), FieldPath prog b.ty steps u →
      fieldSteps p = some (x, steps) → ReadOnly (placePart prog env (placeResult prog fuel env) (evalExpr prog fuel env) (evalResult prog fuel env) p) m
        (.ref {b.ref with path := b.ref.path ++ steps})
  | .var y, steps, _, n, _, h => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.append_nil, placePart, lookupVar, lookup]
    exact ReadOnly.pure _ _
  | .field q f, steps, _, n, path, h => by
    replace h := fieldSteps_field h
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := h
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨mid, first, last⟩ := path.split
    have base : ReadOnly (placeResult prog n env q) m (.ref {b.ref with path := b.ref.path ++ inner}) := by
      cases n with
      | zero => exact ReadOnly.out _ _
      | succ k => exact (fieldsPart lookup m q inner mid k first hq).nested 1
    have step : fieldStep prog env q f = pure (.field f) := by
      cases last
      by_cases len : (f == "_len") = true
      · cases ty : Interp.placeTy prog env q with
        | none => simp [fieldStep, len, ty]
        | some w =>
          obtain rfl := interpTy_fields lookup q inner _ hq first ty
          simp [fieldStep, len, ty]
      · simp [fieldStep, len]
    simp only [placePart, step]
    refine base.bind ?_
    simp only [← List.append_assoc]
    exact ReadOnly.pure _ m
  | .index .., _, _, _, _, h | .transferred _, _, _, _, _, h | .deref .., _, _, _, _, h => by simp [fieldSteps] at h

/-- Evaluating a place of fields gives a reference to it. -/
theorem fieldsResult {prog : Program} {env : Env} {x : Name} {b : Binding} (lookup : env.lookup x = some b)
    (m : Machine) (p : Place) (steps : List Step) {u : Ty} (fuel : Nat) (path : FieldPath prog b.ty steps u)
    (h : fieldSteps p = some (x, steps)) :
    ReadOnly (placeResult prog fuel env p) m (.ref {b.ref with path := b.ref.path ++ steps}) := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n => exact (fieldsPart lookup m p steps u n path h).nested 1

/-- Locating a field appends the field steps to the variable's path in
its cell and changes nothing. -/
theorem placeRef_fields {prog : Program} {env : Env} {x : Name} {b : Binding} (lookup : env.lookup x = some b)
    (m : Machine) (p : Place) (steps : List Step) {u : Ty} (fuel : Nat) (path : FieldPath prog b.ty steps u)
    (h : fieldSteps p = some (x, steps)) :
    ReadOnly (placeRef prog fuel env p) m {b.ref with path := b.ref.path ++ steps} := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    simp only [placeRef]
    exact ReadOnly.nested 1 ((fieldsPart lookup m p steps u n path h).bind (ReadOnly.pure _ m))

mutual
/-- A whole value has no list, so a copy of it with memory of its own is the
value itself. -/
theorem WholeValue.apart_self {prog : Program} {t : Ty} {v : Value} :
    WholeValue prog t v → ∀ n, v.apart n = v
  | .scalar typed, n => by cases typed <;> cases n <;> rfl
  | .struct _ fields, 0 => rfl
  | .struct _ fields, n + 1 => by rw [Value.apart, fields.apart_self n]

theorem WholeFields.apart_self {prog : Program} {ds : List (Name × Ty)} {fs : List (Name × Value)} :
    WholeFields prog ds fs → ∀ n, (fs.map fun (f, w) => (f, Value.apart n w)) = fs
  | .nil, _ => rfl
  | .cons head tail, n => by
    rw [List.map_cons, tail.apart_self n]
    simp only [head.apart_self n]
end

/-- Without a copy initializer, copying a whole value gives the value. -/
theorem copiedWhole {prog : Program} {t : Ty} {w : Value} (structs : ∀ sd ∈ prog.structs, sd.copyInit = none)
    (whole : WholeValue prog t w) (fuel : Nat) (ev : Evaluators) (m : Machine) :
    ReadOnly (copied prog fuel ev w) m w := by
  have none : ownsInits prog true = false := by
    simp only [ownsInits, declaresInit, ite_true, List.any_eq_false]
    intro sd mem
    simp [structs sd mem]
  unfold copied
  rw [none]
  intro depth _
  left
  simp only [Bool.false_eq_true, ite_false]
  unfold ownMemory
  rw [runReadBind, runGet]
  simp only [whole.apart_self, ite_self]
  rfl

/-- A scalar has no memory of its own that a copy would need anew. -/
theorem ownScalar {t : Ty} {w : Value} (typed : ScalarValue t w) (m : Machine) : ReadOnly (ownMemory w) m w := by
  intro depth _
  left
  unfold ownMemory
  rw [runReadBind, runGet]
  simp only [show w.apart partDepth = w by cases typed <;> rfl, ite_self]
  rfl

/-- The copy of a scalar is the scalar, whatever copy initializers the
program declares. -/
theorem copiedScalar {t : Ty} {w : Value} (typed : ScalarValue t w) (prog : Program) (fuel : Nat) (ev : Evaluators)
    (m : Machine) : ReadOnly (copied prog fuel ev w) m w := by
  unfold copied
  split
  · cases fuel <;> cases typed <;> exact ReadOnly.pure _ _
  · exact ownScalar typed m

/-- Reading a scalar at a field path needs the value of that
field only. The rest of the struct may be under construction. -/
theorem fieldValue {prog : Program} {env : Env} {x : Name} {b : Binding} {p : Place}
    {steps : List Step} {t u : Ty} {m : Machine} {c w : Value} (lookup : env.lookup x = some b)
    (held : partAt m.store b.ref = some c) (typed : FieldPath prog b.ty steps t) (path : fieldSteps p = some (x, steps))
    (part : c.part steps = some w) (sw : ScalarValue u w)
    (fuel : Nat) : Gives (evalExpr prog fuel env (.place p)) m (ScalarValue u) := by
  obtain ⟨cell, slot, inner⟩ := Option.bind_eq_some_iff.mp held
  cases fuel with
  | zero => exact Gives.out m sw
  | succ n =>
    refine ⟨w, sw, ReadOnly.nested 1 ((fieldsResult lookup m p steps n typed path).bind ?_)⟩
    have read := readPart (r := {b.ref with path := b.ref.path ++ steps}) slot
      (by simp [Value.part_append, inner, part]) sw
    exact read.bind (copiedScalar sw prog n _ m)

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
    have deinit := noDeinit _ found.mem
    simp only [destroy, empty, Bool.false_and, Bool.false_eq_true, ite_false]
    refine ReadOnly.nested 3 ?_
    simp only [initialized_settled _ init, dataStruct_found found.found, deinit, Bool.true_or, ite_true]
    exact destroyFields noDeinit fields n m

/-- Destroying whole fields, one by one, changes nothing. -/
theorem destroyFields {prog : Program} (noDeinit : NoDeinit prog) : {ds : List (Name × Ty)} →
    {fs : List (Name × Value)} → WholeFields prog ds fs → (fuel : Nat) → (m : Machine) →
    ReadOnly (fs.forM fun x => unless x.2.empty do destroy prog fuel x.2) m ()
  | _, _, .nil, _, m => ReadOnly.pure () m
  | _, _, .cons head tail, fuel, m => by
    rw [List.forM]
    simp only [head.notEmpty, Bool.false_eq_true, ite_false]
    exact (destroyWhole noDeinit head fuel m).bind (destroyFields noDeinit tail fuel m)
end

/-- Destroying the temporary in the cell `loc`, which holds a whole value
of a program none of whose structs has a destructor, empties that cell, or
leaves the value there (`keepsBytes`), and changes nothing else. -/
theorem destroyTemp {prog : Program} (noDeinit : NoDeinit prog) {t : Ty} {m : Machine} {loc : Nat}
    {v : Value} (slot : m.store[loc]? = some v) (whole : WholeValue prog t v) (fuel : Nat) :
    Executes (destroyRef ⟨loc, []⟩ (destroy prog fuel)) m
      (fun _ store => ∃ w, (w = v ∨ w = v.blank) ∧ store = m.store.set! loc w) := by
  unfold destroyRef
  refine (inspectRoot slot).bindExec ?_
  simp only [Ref.throughBytes, List.any_nil, Bool.or_self, Bool.false_and, Bool.false_eq_true, ite_false]
  refine Executes.unlessKept ?_ ((writeRoot slot v.blank).bind fun _ s stored => ?_)
  · rintro -
    exact ⟨v, .inl rfl, by obtain ⟨lt, eq⟩ := getElem?_eq_some_iff.mp slot; simp [Array.setIfInBounds, lt, ← eq]⟩
  exact (destroyWhole noDeinit whole fuel s).executes.weaken fun _ _ ⟨_, same⟩ => ⟨_, .inr rfl, same ▸ stored⟩

end MojoGrimoire.Soundness
