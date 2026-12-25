import MojoGrimoireProofs.Soundness.CallFrame
import MojoGrimoireProofs.Soundness.ScalarTyping

/-!
Scalar operands retain either a value or a reference to a complete
scalar in a cell, including a field or a list element. Evaluation and
subsequent loading may consume different fuel and depth. An operand may call a function, which adds cells and keeps every
scalar part at the same type, even inside a changed struct. An
operand located before a later one is evaluated
still holds a value of its type when the operation loads it. Dropping
nothing, and destroying a complete scalar, change nothing.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A scalar operand determined by evaluation, before loading: a value of
the type `t`, or a reference to a part of a cell of `store` that holds a
scalar of it: a scalar variable, a field of a struct parameter, or an
element of a list variable. -/
inductive OperandAt (store : Array Value) (t : Ty) : Operand → Prop where
  | val {v} (typed : ValueOf t v) : OperandAt store t (.val v)
  | loc {loc path c w} (slot : store[loc]? = some c) (part : c.part path = some w)
      (typed : ScalarValue t w) : OperandAt store t (.loc ⟨loc, path⟩)

/-- All scalar operands load at the ordinary rank. -/
theorem OperandAt.rank {store t o} (h : OperandAt store t o) : o.rank = 2 := by cases h <;> rfl

/-- An operand keeps its type in a store that overwrites its own. -/
theorem OperandAt.overwrite {fields env store store' t o} (h : OperandAt store t o)
    (ext : OverwritesAt fields env store store') : OperandAt store' t o := by
  cases h with
  | val typed => exact .val typed
  | @loc loc path c w slot part typed =>
    have held : partAt store ⟨loc, path⟩ = some w := by simp [partAt, slot, part]
    -- Scalar typing is independent of the program's declarations.
    obtain ⟨_, current, whole⟩ := ext.whole (prog := {funs := [], structs := []}) held (.scalar typed)
      (fun _ eq => by rw [eq] at typed; cases typed)
    obtain ⟨_, now, get⟩ := Option.bind_eq_some_iff.mp current
    exact .loc now get (whole.toScalar typed.isScalar)

/-- Inspecting the part that a reference names gives it, with no change,
whether or not it holds a value. -/
theorem inspectRun {m : Machine} {r : Ref} {w : Value} (part : partAt m.store r = some w) :
    (inspectRef r).run m = (.ok w, m) := by
  obtain ⟨v, slot, get⟩ := Option.bind_eq_some_iff.mp part
  have state : (MonadState.get : StepM Machine) m = (.ok m, m) := rfl
  simp [inspectRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, slot, Value.part_get get]
  rfl

/-- The part of a cell at a path, inspected with no change. -/
theorem inspectPart {m : Machine} {r : Ref} {c w : Value} (slot : m.store[r.loc]? = some c)
    (part : c.part r.path = some w) : ReadOnly (inspectRef r) m w :=
  .ofStep fun depth => inspectRun (m := {m with depth, deferred := []}) (by simp [partAt, slot, part])

/-- A scalar at a path of a cell is read with no change. -/
theorem readPart {m : Machine} {r : Ref} {c w : Value} {t : Ty} (slot : m.store[r.loc]? = some c)
    (part : c.part r.path = some w) (typed : ScalarValue t w) (elements : Bool := true) :
    ReadOnly (readRef r elements) m w := by
  exact (inspectPart slot part).readRef (by cases typed <;> rfl) elements

/-- A located scalar can be read at every depth without changing the machine. -/
theorem readSlot {m : Machine} {b : Binding} {t w} (slot : slotAt m b [] = some w)
    (typed : ScalarValue t w) (elements : Bool := true) : ReadOnly (readRef b.ref elements) m w := by
  obtain ⟨_, cell, part⟩ := Option.bind_eq_some_iff.mp slot
  exact readPart cell (by simpa using part) typed elements

/-- The root of a cell that holds a complete scalar can be read at every
depth without changing the machine. -/
theorem readRoot {m : Machine} {loc : Nat} {t w} (slot : m.store[loc]? = some w)
    (typed : ScalarValue t w) (elements : Bool := true) : ReadOnly (readRef ⟨loc, []⟩ elements) m w := by
  let b : Binding := ⟨⟨loc, []⟩, true, t, false, none⟩
  have at_ : slotAt m b [] = some w := by simp [slotAt, b, slot, Value.part]
  exact readSlot at_ typed elements

/-- A known plain variable gives its reference at every fuel. -/
theorem variableResult {env : Env} {x : Name} {b : Binding} (name : env.lookup x = some b)
    (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (placeResult prog fuel env (.var x)) m (.ref b.ref) := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    simp only [placeResult, placePart, lookupVar, name]
    exact (ReadOnly.pure _ _).nested 1

/-- Reference lookup for a known plain variable at every fuel. -/
theorem readVariableRef {env : Env} {x : Name} {b : Binding} (name : env.lookup x = some b)
    (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (placeRef prog fuel env (.var x)) m b.ref := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    simp only [placeRef, placePart, lookupVar, name]
    exact (ReadOnly.pure _ _).nested 1

/-- Evaluating a place locates it, reads it and copies what it reads. -/
theorem evalExpr_place (prog : Program) (n : Nat) (env : Env) (p : Place) :
    evalExpr prog (n + 1) env (.place p) =
      nested 1 (placeResult prog n env p >>= fun r => r.read >>= copied prog n (evaluators prog n env)) := rfl

/-- The operand of a place that no operation reads late locates it. -/
theorem evalOperand_place (prog : Program) (n : Nat) (env : Env) (p : Place) :
    evalOperand prog (n + 1) env (.place p) =
      nested 1 (placeResult prog n env p >>= fun r => pure (Operand.ofResult r)) := rfl

/-- The result of a place is its value. -/
theorem evalResult_place (prog : Program) (n : Nat) (env : Env) (p : Place) :
    evalResult prog (n + 1) env (.place p) =
      nested 1 (evalExpr prog n env (.place p) >>= fun v => pure (.value v)) := rfl

/-- A read-only computation runs, keeping every cell of the store. -/
theorem Gives.exec {fields : List Ref} {α : Type} {act : EvalM α} {m : Machine} {q : α → Prop} {env : Env} {ret}
    (h : Gives act m q) : Executes act m (fun a store => q a ∧ OverwritesAt fields env m.store store) ret := by
  obtain ⟨a, qa, read⟩ := h
  exact read.executes.weaken fun _ _ ⟨eq, same⟩ => ⟨eq ▸ qa, same ▸ OverwritesAt.refl _ _⟩

/-- The value, operand and result forms of an expression of the type `t`,
run from the machine `m` at the fuel `fuel`. Each gives a value of the
type and keeps every cell of the store, but may overwrite a scalar in a
cell of a variable of `env` with another of the same type; an operand
located in a cell holds a value of its type in the store it leaves. -/
structure ScalarEvaluationAt (fields : List Ref) (prog : Program) (fuel : Nat) (env : Env) (m : Machine) (e : Expr)
    (t : Ty) : Prop where
  value : Executes (evalExpr prog fuel env e) m (fun v store => ValueOf t v ∧ OverwritesAt fields env m.store store)
  operand : Executes (evalOperand prog fuel env e) m
    (fun o store => OperandAt store t o ∧ OverwritesAt fields env m.store store)
  result : Executes (evalResult prog fuel env e) m (fun r store => Returns t r ∧ OverwritesAt fields env m.store store)

/-- The case in which calls can overwrite only scalar cells. -/
abbrev ScalarEvaluation := ScalarEvaluationAt []

/-- At every budget, dropping the empty schedule is read-only. -/
theorem dropEmptyRead (prog : Program) (fuel : Nat) (env : Env) (m : Machine) :
    ReadOnly (dropAll prog fuel env []) m () := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n => exact (ReadOnly.pure _ _).nested 1

/-- Destroying a complete scalar changes nothing and can exhaust the budget. -/
theorem destroyScalar {t v} (h : ScalarValue t v) (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (destroy prog fuel v) m () := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n => cases h <;> exact (ReadOnly.pure _ _).nested 3

/-- The root of a cell that holds a list can be read without its elements,
at every depth, without changing the machine. -/
theorem readListRoot {m : Machine} {loc : Nat} {es : Storage Value} {cap : Nat} (slot : m.store[loc]? = some (.list es cap)) :
    ReadOnly (readRef ⟨loc, []⟩ (elements := false)) m (.list es cap) := by
  unfold readRef
  rw [lift_bind]
  refine (inspectPart (r := ⟨loc, []⟩) slot rfl).bind ?_
  change ReadOnly (liftM (noteAccess ⟨loc, []⟩ .read true >>= fun _ => Pure.pure (Value.list es cap))) m _
  rw [lift_bind]
  exact (ReadOnly.noted _ _ _ _).bind (.pure _ _)

/-- Counting through `n` numbers runs the action on each, in order. -/
theorem forM_steps {m : Type → Type} [Monad m] (n : Nat) (f : (i : Nat) → i < n → m Unit) :
    ∃ steps : (k : Nat) → k ≤ n → m Unit, Nat.forM n f = steps n (Nat.le_refl n) ∧
      steps 0 (Nat.zero_le n) = pure () ∧
      ∀ k (lt : k < n), steps (k + 1) lt = (do f (n - k - 1) (by omega); steps k (Nat.le_of_lt lt)) :=
  ⟨_, rfl, rfl, fun _ _ => rfl⟩

/-- The first element of a list that has any is one of its elements. -/
theorem first_mem {es : Storage Value} (some : (!es.isEmpty) = true) : es.elem 0 ∈ es.toList := by
  rw [Storage.toList_eq]
  simp only [Storage.isEmpty, Bool.not_eq_true', beq_eq_false_iff_ne] at some
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩

end MojoGrimoire.Soundness
