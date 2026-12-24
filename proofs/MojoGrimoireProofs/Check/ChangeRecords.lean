import MojoGrimoireProofs.Check.RefReads
import MojoGrimoireProofs.Check.PlaceCases

/-!
What the checker records when a place is changed: the shape of the place, or
that of the variable a reference bound with `ref` points to. A change
invalidates the references into the elements of a list below that shape.
When every reference in scope points into a whole variable (`VarOrigins`),
it invalidates none, and changes nothing else.
-/

namespace MojoGrimoire.Check.RefFacts

open MojoGrimoire.Core TypeCleanup CallInput RootCleanup

/-- The variables bound with `ref` among `vars` point into whole
variables: each of their origins is a variable, and has its shape. No
variable holds a pointer. -/
structure VarOrigins (vars : List VarState) : Prop where
  refs : ∀ v ∈ vars, ∀ os ss m tmp, v.access = .alias os ss m tmp →
    (∀ o ∈ os, ∃ z, o = .var z) ∧ ss = os.map fun o => ((splitPlace o).1, [])
  plain : ∀ v ∈ vars, holdsPointer v.ty = false

/-- A reference to a variable has the shape of that variable. -/
theorem VarOrigins.single {vars : List VarState} {v : VarState} {r y : Name} {ss : List Shape} {m tmp : Bool}
    (whole : VarOrigins vars) (found : vars.find? (·.name == r) = some v)
    (access : v.access = .alias [.var y] ss m tmp) : ss = [(y, [])] := by
  simpa [splitPlace_var] using (whole.refs v (List.mem_of_find?_eq_some found) _ _ _ _ access).2

/-- A variable bound with `ref` to the variable `y` may be `y` only. -/
theorem resolvePlace_refVar {vars : List VarState} {r y : Name} {v : VarState} {ss : List Shape} {m tmp : Bool}
    (found : vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] ss m tmp) :
    resolvePlace vars (.var r) = [.var y] :=
  resolvePlace_alias (p := .var r) found access

/-- A loop whose every step yields the value it is given gives that value. -/
theorem forIn_keep {α β : Type} (xs : List α) (f : α → β → CheckM (ForInStep β))
    (skip : ∀ x ∈ xs, ∀ b, f x b = pure (.yield b)) (b : β) : forIn xs b f = pure b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, skip x (by simp), pure_bind]
    exact ih (fun y hy => skip y (by simp [hy])) b

/-- No step of a whole variable is left below any part. -/
theorem stepRests_whole (n : Nat) (a : List ShapeStep) : ∀ r ∈ stepRests.go n a [], r = [] := by
  induction n generalizing a with
  | zero => simp [stepRests.go]
  | succ n ih =>
    intro r mem
    cases a with
    | nil => simpa [stepRests.go] using mem
    | cons s a =>
      cases s <;> simp only [stepRests.go, fieldEnds, List.not_mem_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at mem
      exact ih _ r mem

/-- A change invalidates no reference into a whole variable. -/
theorem invalidatedBy_varOrigins (m : Shape) {s : State} (whole : VarOrigins s.vars) :
    (invalidatedBy m).run s = .ok ([], s) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  unfold invalidatedBy
  rw [bind_value get]
  rw [forIn_keep s.vars _ (by
    intro v member acc
    have targets : (originShapes v.ty).any (invalidates m) = false := by
      rw [originShapes_plain (whole.plain v member)]; rfl
    simp only [targets, Bool.false_eq_true, ite_false]
    cases access : v.access with
    | alias os ss mu tmp =>
      have none : ss.any (invalidates m) = false := by
        rw [(whole.refs v member os ss mu tmp access).2, List.any_eq_false]
        intro shape inShapes
        obtain ⟨o, -, rfl⟩ := List.mem_map.mp inShapes
        have rests : (stepRests (inPlace m.2) (inPlace [])).any (·.contains .listElem) = false := by
          rw [List.any_eq_false]
          intro r mem
          rw [stepRests_whole _ _ r mem]
          simp
        simp [invalidates, rests]
      simp [none]
    | _ => rfl)]
  rfl

/-- Recording a change of a place of one shape that invalidates no
reference appends the shape to the changes and changes nothing else. -/
theorem changePlace_shape {prog : Program} {s : State} {p : Place} {shape : Shape}
    (shapes : (placeShapes prog p).run s = .ok ([shape], s))
    (unchanged : (invalidatedBy shape).run s = .ok ([], s)) :
    (changePlace prog p).run s = .ok ((), {s with changes := s.changes.push shape}) := by
  unfold changePlace
  rw [bind_value shapes]
  simp only [List.forIn_cons, List.forIn_nil, pure_bind, bind_assoc]
  rw [bind_value unchanged]
  change Except.ok (ε := CheckError) ((), {s with stale := union s.stale [], changes := s.changes.push shape}) = _
  simp [union]

/-- A change of a variable bound with `ref` to the variable `y` is recorded
on `y`, as a whole. When every reference in scope points into whole
variables, it invalidates none and changes nothing else. -/
theorem changePlace_refVar (prog : Program) {s : State} {r y : Name} {v : VarState} {ss : List Shape} {m tmp : Bool}
    (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] ss m tmp)
    (whole : VarOrigins s.vars) :
    (changePlace prog (.var r)).run s = .ok ((), {s with changes := s.changes.push (y, [])}) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  refine changePlace_shape ?_ (invalidatedBy_varOrigins (y, []) whole)
  have shape := whole.single found access
  subst shape
  obtain ⟨n, t, a, u, mo, pi, i1, i2⟩ := v
  dsimp only at access
  subst access
  unfold placeShapes
  rw [shapeOf_var, pure_bind, bind_value get]
  dsimp only
  rw [splitPlace_var, found]
  dsimp only
  simp only [List.map_cons, List.map_nil, List.drop_nil, ite_self, List.append_nil]
  rfl

end MojoGrimoire.Check.RefFacts

namespace MojoGrimoire.Check
open MojoGrimoire.Core TypeCleanup CallInput RootCleanup

/-- Recording a change of a place of a variable that is no reference
appends its known shape and otherwise preserves the state when it
invalidates no reference. -/
theorem changePlace_known {prog : Program} {s : State} {p : Place} {v : VarState} {shape : Shape}
    (found : s.vars.find? (·.name == (splitPlace p).1) = some v) (notAlias : ∀ os ss m tmp, v.access ≠ .alias os ss m tmp)
    (typed : (shapeOf prog p).run s = .ok (((splitPlace p).1, shape.2), s)) (root : shape.1 = (splitPlace p).1)
    (unchanged : (invalidatedBy shape).run s = .ok ([], s)) :
    (changePlace prog p).run s = .ok ((), {s with changes := s.changes.push shape}) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  refine RefFacts.changePlace_shape ?_ unchanged
  unfold placeShapes
  rw [bind_value typed]
  dsimp only
  rw [bind_value get, found]
  obtain ⟨x, steps⟩ := shape
  cases root
  split
  · next h => cases h; exact absurd rfl (notAlias _ _ _ _)
  · rfl

end MojoGrimoire.Check
