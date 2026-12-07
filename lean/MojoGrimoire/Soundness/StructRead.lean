import MojoGrimoire.Soundness.StructValue
import MojoGrimoire.Soundness.ScalarStore
import MojoGrimoire.Soundness.ReadOnly

/-!
Reading a field of a struct parameter, and destroying the temporary that
a call made for a construction passed to a `read` parameter. A place
`x.f.g` of fields of a variable is located by its variable's cell with
the path of its fields, `[f, g]`, read as the value there. Destroying a whole value of a program none of whose structs has a
destructor changes nothing: a struct with no `__deinit__` is destroyed
by destroying its fields in order. A temporary that holds a whole value is cleared and its value destroyed, which leaves
its blank in the cell and changes nothing else.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The variable a place of fields starts from, and the path of its fields:
`x.f.g` gives `x` and `[f, g]`. Any other place gives none. -/
def fieldSteps : Place → Option (Name × List Step)
  | .var x => some (x, [])
  | .field q f => (fieldSteps q).map fun (x, steps) => (x, steps ++ [.field f])
  | _ => none

/-- A place of fields is located, with no change, by the cell of its
variable and the path of its fields. -/
theorem placeRef_fields {prog : Program} {env : Env} {x : Name} {b : Binding} (lookup : env.lookup x = some b)
    (m : Machine) : ∀ (p : Place) (steps : List Step) (fuel : Nat), fieldSteps p = some (x, steps) →
      ReadOnly (placeRef prog fuel env p) m {b.ref with path := b.ref.path ++ steps}
  | _, _, 0, _ => ReadOnly.out _ _
  | .var y, steps, n + 1, h => by
    simp only [fieldSteps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.append_nil]
    exact (readVariableRef lookup prog (n + 1) m)
  | .field q f, steps, n + 1, h => by
    simp only [fieldSteps, Option.map_eq_some_iff] at h
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := h
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    simp only [placeRef]
    refine ReadOnly.nested 1 ((placeRef_fields lookup m q inner n hq).bind ?_)
    have eq : b.ref.path ++ inner ++ [Step.field f] = b.ref.path ++ (inner ++ [Step.field f]) := List.append_assoc _ _ _
    simp only [eq]
    exact ReadOnly.pure _ m
  | .index .., _, _ + 1, h | .transferred _, _, _ + 1, h => by simp [fieldSteps] at h

/-- A place of fields of a variable whose cell holds, at the root, a whole
value, reaches a scalar of the type its path leads to, and is read, as a
value, with no change. -/
theorem fieldValue {prog : Program} {env : Env} {x : Name} {b : Binding} {p : Place}
    {steps : List Step} {t u : Ty} {m : Machine} {c : Value} (lookup : env.lookup x = some b)
    (root : b.ref.path = []) (slot : m.store[b.ref.loc]? = some c) (whole : WholeValue prog t c)
    (path : fieldSteps p = some (x, steps)) (typed : FieldPath prog t steps u) (scalar : u = .int ∨ u = .bool)
    (fuel : Nat) : Gives (evalExpr prog fuel env (.place p)) m (ScalarValue u) := by
  obtain ⟨w, part, hw⟩ := whole.get typed
  have sw := hw.toScalar scalar
  cases fuel with
  | zero => exact Gives.out m sw
  | succ n =>
    refine ⟨w, sw, ReadOnly.nested 1 ((placeRef_fields lookup m p steps n path).bind ?_)⟩
    exact readPart (r := {b.ref with path := b.ref.path ++ steps}) slot (by simpa [root] using part) sw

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

/-- Destroying the temporary in the cell `loc`, which holds a whole value
of a program none of whose structs has a destructor, leaves its blank in
the cell and changes nothing else. -/
theorem destroyTemp {prog : Program} (noDeinit : NoDeinit prog) {t : Ty} {m : Machine} {loc : Nat}
    {v : Value} (slot : m.store[loc]? = some v) (whole : WholeValue prog t v) (fuel : Nat) :
    Executes (destroyRef ⟨loc, []⟩ (destroy prog fuel)) m
      (fun _ store => store = m.store.set! loc v.blank) := by
  unfold destroyRef
  refine (inspectRoot slot).bindExec ?_
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  refine (writeRoot slot v.blank).bind fun _ s stored => ?_
  exact (destroyWhole noDeinit whole fuel s).executes.weaken fun _ _ ⟨_, same⟩ => same ▸ stored

end MojoGrimoire.Soundness
