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
  | loc {loc path c w} (slot : store[loc]? = some c) (part : c.get path = some w)
      (typed : ScalarValue t w) : OperandAt store t (.loc ⟨loc, path⟩)

/-- All scalar operands load at the ordinary rank. -/
theorem OperandAt.rank {store t o} (h : OperandAt store t o) : o.rank = 2 := by cases h <;> rfl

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

/-- A located scalar can be read at every depth without changing the machine. -/
theorem readSlot {m : Machine} {b : Binding} {t w} (slot : slotAt m b [] = some w)
    (typed : ScalarValue t w) (elements : Bool := true) : ReadOnly (readRef b.ref elements) m w :=
  fun d => .inl (readScalarSlot (m := {m with depth := d}) slot typed elements)

/-- The root of a cell that holds a complete scalar can be read at every
depth without changing the machine. -/
theorem readRoot {m : Machine} {loc : Nat} {t w} (slot : m.store[loc]? = some w)
    (typed : ScalarValue t w) (elements : Bool := true) : ReadOnly (readRef ⟨loc, []⟩ elements) m w := by
  let b : Binding := ⟨⟨loc, []⟩, true, t, false⟩
  have at_ : slotAt m b [] = some w := by simp [slotAt, b, slot, Value.get]
  exact readSlot at_ typed elements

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

end MojoGrimoire.Soundness
