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

/-- An operand keeps its type in a store that overwrites its own. -/
theorem OperandAt.overwrite {fields env store store' t o} (h : OperandAt store t o)
    (ext : OverwritesAt fields env store store') : OperandAt store' t o := by
  cases h with
  | val typed => exact .val typed
  | @loc loc path c w slot part typed =>
    have held : partAt store ⟨loc, path⟩ = some w := by simp [partAt, slot, part]
    -- Scalar typing is independent of the program's declarations.
    obtain ⟨_, current, whole⟩ := ext.whole (prog := ⟨[], [], []⟩) held (.scalar typed)
      (fun _ eq => by rw [eq] at typed; cases typed)
    obtain ⟨_, now, get⟩ := Option.bind_eq_some_iff.mp current
    exact .loc now get (whole.toScalar typed.isScalar)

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
theorem Gives.exec {fields : List Ref} {α : Type} {act : EvalM α} {m : Machine} {q : α → Prop} {env : Env} {ret}
    (h : Gives act m q) : Executes act m (fun a store => q a ∧ OverwritesAt fields env m.store store) ret := by
  obtain ⟨a, qa, read⟩ := h
  exact read.executes.weaken fun _ _ ⟨eq, same⟩ => ⟨eq ▸ qa, same ▸ OverwritesAt.refl _ _⟩

/-- The root of a cell that holds a list can be read without its elements,
at every depth, without changing the machine. -/
theorem readListRoot {m : Machine} {loc : Nat} {es : List Value} (slot : m.store[loc]? = some (.list es)) :
    ReadOnly (readRef ⟨loc, []⟩ (elements := false)) m (.list es) := by
  unfold readRef
  exact (inspectPart (r := ⟨loc, []⟩) slot rfl).bind (ReadOnly.pure _ _)

end MojoGrimoire.Soundness
