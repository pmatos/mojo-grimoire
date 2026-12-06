import MojoGrimoire.Soundness.CallFrame
import MojoGrimoire.Soundness.ScalarTyping

/-!
Scalar operands retain either a value or the root of a complete scalar
cell. Evaluation and subsequent loading may consume different fuel and
depth. An operand may call a function, which adds cells and keeps every
cell it had but those of variables it overwrites with scalars of the
same types, so an operand located before a later one is evaluated
still holds a value of its type when the operation loads it. Dropping
nothing, and destroying a complete scalar, change nothing.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A scalar operand determined by evaluation, before loading: a value of
the type `t`, or the root of a cell of `store` that holds a scalar of it. -/
inductive OperandAt (store : Array Value) (t : Ty) : Operand → Prop where
  | val {v} (typed : ValueOf t v) : OperandAt store t (.val v)
  | loc {loc w} (slot : store[loc]? = some w) (typed : ScalarValue t w) :
      OperandAt store t (.loc ⟨loc, []⟩)

/-- All scalar operands load at the ordinary rank. -/
theorem OperandAt.rank {store t o} (h : OperandAt store t o) : o.rank = 2 := by cases h <;> rfl

/-- An operand keeps its type in a store that overwrites its own. -/
theorem OperandAt.overwrite {env store store' t o} (h : OperandAt store t o)
    (ext : Overwrites env store store') : OperandAt store' t o := by
  cases h with
  | val typed => exact .val typed
  | loc slot typed =>
    obtain ⟨w', slot', typed'⟩ := ext.scalar slot typed
    exact .loc slot' typed'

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

/-- Loading a typed operand at any fuel preserves its type and the machine. -/
theorem OperandAt.load {m : Machine} {t o} (h : OperandAt m.store t o) (prog : Program) (fuel : Nat)
    (env : Env) : Gives (loadOperand prog fuel env o) m (ValueOf t) := by
  cases h with
  | val hv =>
    cases fuel with
    | zero => exact Gives.out m hv
    | succ n => exact (Gives.pure m hv).nested 1
  | loc slot hv =>
    cases fuel with
    | zero => exact Gives.out m hv.valueOf
    | succ n => exact ⟨_, hv.valueOf, (readRoot slot hv).nested 1⟩

/-- Reference lookup for a known plain variable at every fuel. -/
theorem readVariableRef {env : Env} {x : Name} {b : Binding} (name : env.lookup x = some b)
    (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (placeRef prog fuel env (.var x)) m b.ref := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    simp only [placeRef, lookupVar, name]
    exact (ReadOnly.pure _ _).nested 1

/-- A read-only computation runs, keeping every cell of the store. -/
theorem Gives.exec {α : Type} {act : EvalM α} {m : Machine} {q : α → Prop} {env : Env} {ret}
    (h : Gives act m q) : Executes act m (fun a store => q a ∧ Overwrites env m.store store) ret := by
  obtain ⟨a, qa, read⟩ := h
  exact read.executes.weaken fun _ _ ⟨eq, same⟩ => ⟨eq ▸ qa, same ▸ Overwrites.refl _ _⟩

/-- The value, operand and result forms of an expression of the type `t`,
run from the machine `m` at the fuel `fuel`. Each gives a value of the
type and keeps every cell of the store, but may overwrite a scalar in a
cell of a variable of `env` with another of the same type; an operand
located in a cell holds a value of its type in the store it leaves. -/
structure ScalarEvaluation (prog : Program) (fuel : Nat) (env : Env) (m : Machine) (e : Expr)
    (t : Ty) : Prop where
  value : Executes (evalExpr prog fuel env e) m (fun v store => ValueOf t v ∧ Overwrites env m.store store)
  operand : Executes (evalOperand prog fuel env e) m
    (fun o store => OperandAt store t o ∧ Overwrites env m.store store)
  result : Executes (evalResult prog fuel env e) m (fun r store => Returns t r ∧ Overwrites env m.store store)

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
