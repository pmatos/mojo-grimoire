import MojoGrimoire.Soundness.ReadOnly
import MojoGrimoire.Soundness.ScalarTyping

/-!
Scalar operands retain either a value or a reference to a complete slot.
Evaluation and subsequent loading may consume different fuel and depth.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A scalar operand determined by evaluation, before loading. -/
inductive OperandAt (m : Machine) (t : Ty) : Operand → Prop where
  | val {v} (typed : ScalarValue t v) : OperandAt m t (.val v)
  | loc {b w} (slot : slotAt m b [] = some w) (typed : ScalarValue t w) :
      OperandAt m t (.loc b.ref)

/-- A result containing a scalar value. -/
inductive ResultAt (t : Ty) : Result → Prop where
  | value {v} (typed : ScalarValue t v) : ResultAt t (.value v)

/-- All scalar operands load at the ordinary rank. -/
theorem OperandAt.rank {m t o} (h : OperandAt m t o) : o.rank = 2 := by cases h <;> rfl

/-- A located scalar can be read at every depth without changing the machine. -/
theorem readSlot {m : Machine} {b : Binding} {t w} (slot : slotAt m b [] = some w)
    (typed : ScalarValue t w) : ReadOnly (readRef b.ref) m w :=
  fun _ => .inl (readScalarSlot slot typed)

/-- Loading a typed operand at any fuel preserves its type and the machine. -/
theorem OperandAt.load {m t o} (h : OperandAt m t o) (prog : Program) (fuel : Nat)
    (env : Env) : Gives (loadOperand prog fuel env o) m (ScalarValue t) := by
  cases h with
  | val hv =>
    cases fuel with
    | zero => exact Gives.out m hv
    | succ n => exact (Gives.pure m hv).nested 1
  | loc slot hv =>
    cases fuel with
    | zero => exact Gives.out m hv
    | succ n => exact ⟨_, hv, (readSlot slot hv).nested 1⟩

/-- Reference lookup for a known plain variable at every fuel. -/
theorem readVariableRef {env : Env} {x : Name} {b : Binding} (name : env.lookup x = some b)
    (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (placeRef prog fuel env (.var x)) m b.ref := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    simp only [placeRef, lookupVar, name]
    exact (ReadOnly.pure _ _).nested 1

/-- Binding and complete value of the local used by the variable rule. -/
theorem typedVariableSlot {prog live s env m} (agree : FrameAgrees prog live s env m)
    (use : ∀ x, live x []) {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v)
    (scalar : v.ty = .int ∨ v.ty = .bool) (init : initialized v.uninit [] = true) :
    ∃ b w, env.lookup x = some b ∧ slotAt m b [] = some w ∧ ScalarValue v.ty w := by
  have name := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  have known : partTy prog v.ty [] ≠ .unknown := by rcases scalar with h | h <;> simp [partTy, h]
  obtain ⟨b, w, lookup, slot, typed⟩ := agree.read (List.mem_of_find?_eq_some found)
    (use v.name) known init
  refine ⟨b, w, name ▸ lookup, slot, ?_⟩
  change ValueAt prog v.ty w at typed
  rcases scalar with h | h <;> rw [h] at typed ⊢ <;> cases typed <;> constructor

/-- The value, operand and result forms of a scalar expression at each fuel. -/
structure ScalarEvaluation (prog : Program) (env : Env) (m : Machine) (e : Expr) (t : Ty) : Prop where
  value : ∀ fuel, Gives (evalExpr prog fuel env e) m (ScalarValue t)
  operand : ∀ fuel, Gives (evalOperand prog fuel env e) m (OperandAt m t)
  result : ∀ fuel, Gives (evalResult prog fuel env e) m (ResultAt t)

/-- From the value semantics, recover both delayed forms of an expression.
A variable operand keeps the actual location until its operation loads it. -/
theorem ScalarEvaluation.ofValue {prog live s env m e t} (agree : FrameAgrees prog live s env m)
    (use : ∀ x, live x []) (typed : ScalarTyped s.vars e t)
    (value : ∀ fuel, Gives (evalExpr prog fuel env e) m (ScalarValue t)) :
    ScalarEvaluation prog env m e t := by
  obtain ⟨w, hw⟩ := scalarInhabited typed.scalar
  have result (fuel : Nat) : Gives (evalResult prog fuel env e) m (ResultAt t) := by
    cases fuel with
    | zero => exact Gives.out m (.value hw)
    | succ n =>
      have wrap : Gives (do pure (.value (← evalExpr prog n env e))) m (ResultAt t) :=
        (value n).bind fun _ h => Gives.pure m (.value h)
      cases typed <;> exact wrap.nested 1
  refine ⟨value, ?_, result⟩
  intro fuel
  cases fuel with
  | zero => exact Gives.out m (.val hw)
  | succ n =>
    have wrap : Gives (do pure (Operand.ofResult (← evalResult prog n env e))) m (OperandAt m t) :=
      (result n).bind fun _ h => by cases h with | value hv => exact Gives.pure m (.val hv)
    cases typed with
    | int | bool | unary | binary => exact wrap.nested 1
    | var found scalar init =>
      obtain ⟨b, v, name, slot, type⟩ := typedVariableSlot agree use found scalar (init trivial)
      exact ⟨_, .loc slot type, ((readVariableRef name prog n m).bind (ReadOnly.pure (Operand.loc b.ref) m)).nested 1⟩

end MojoGrimoire.Soundness
