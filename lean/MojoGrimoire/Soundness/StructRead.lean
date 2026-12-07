import MojoGrimoire.Soundness.StructValue
import MojoGrimoire.Soundness.ScalarStore
import MojoGrimoire.Soundness.ReadOnly

/-!
Reading a field of a struct parameter, and destroying the temporary that
a call made for a construction passed to a `read` parameter. A place
`x.f.g` of fields of a variable is located by its variable's cell with
the path of its fields, `[f, g]`, read as the value there. A temporary
that holds a whole value is cleared and its value destroyed, which leaves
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

/-- The part of a cell at a path, inspected with no change. -/
theorem inspectPart {m : Machine} {r : Ref} {c w : Value} (slot : m.store[r.loc]? = some c)
    (part : c.get r.path = some w) : ReadOnly (inspectRef r) m w := by
  intro depth
  left
  have state : (get : EvalM Machine) {m with depth} = (.ok {m with depth}, {m with depth}) := rfl
  simp [inspectRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, slot, part]
  rfl

/-- A scalar at a path of a cell is read with no change. -/
theorem readPart {m : Machine} {r : Ref} {c w : Value} {t : Ty} (slot : m.store[r.loc]? = some c)
    (part : c.get r.path = some w) (typed : ScalarValue t w) (elements : Bool := true) :
    ReadOnly (readRef r elements) m w := by
  unfold readRef readValue
  refine (inspectPart slot part).bind ?_
  cases typed <;> cases elements <;> exact ReadOnly.pure _ m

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
