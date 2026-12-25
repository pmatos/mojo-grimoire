import MojoGrimoireProofs.Soundness.Frame
import MojoGrimoireProofs.Soundness.ScalarOperators
import MojoGrimoireProofs.Soundness.Solo

/-!
Scalar literals and variable reads in the executable evaluator, including
exhaustion of either of its finite budgets.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- How a scalar variable may be held: as an owned local or `var`
parameter, as a `read` parameter, or as a `mut` parameter. None is a
reference bound with `ref`. -/
def ScalarAccess (a : Access) : Prop := a = .owned ∨ a = .readOnly ∨ a = .mutable

/-- A variable held as a local or a parameter of the fragment is no
reference bound with `ref`. -/
theorem ScalarAccess.notAlias {a : Access} (h : ScalarAccess a) : ∀ os m o t, a ≠ .alias os m o t := by
  rcases h with rfl | rfl | rfl <;> intros <;> simp

/-- A read-only computation returns the value `w` with its input machine
unchanged, or exhausts its fuel or depth budget. -/
def ReadsAs {α : Type} (act : EvalM α) (m : Machine) (w : α) : Prop :=
  (act.solo m = (.ok w, m)) ∨ (act.solo m).1 = .error (.error .outOfFuel)

/-- A step that cannot pause runs the same as a part of an evaluation. -/
theorem runStep {α : Type} (x : StepM α) (m : Machine) : (Pausing.ofStep x).solo m = x.run m := by
  change _ = x m
  unfold Pausing.solo Pausing.ofStep
  rcases x m with ⟨r | r, s⟩ <;> rfl

/-- A lifted step runs the same as a part of an evaluation. -/
theorem runLift {α : Type} (x : StepM α) (m : Machine) : (liftM x : EvalM α).solo m = x.run m := runStep x m

/-- An integer literal gives its own value at every fuel and depth budget. -/
theorem readInt (prog : Program) (fuel : Nat) (env : Env) (n : Int) (m : Machine) :
    ReadsAs (evalExpr prog fuel env (.int n)) m (.intLit n) := by
  obtain ⟨store, output, d⟩ := m
  cases fuel with
  | zero => right; rfl
  | succ fuel =>
    cases d with
    | zero => right; rfl
    | succ d => left; rfl

/-- A Boolean literal gives its own value at every fuel and depth budget. -/
theorem readBool (prog : Program) (fuel : Nat) (env : Env) (b : Bool) (m : Machine) :
    ReadsAs (evalExpr prog fuel env (.bool b)) m (.bool b) := by
  obtain ⟨store, output, d⟩ := m
  cases fuel with
  | zero => right; rfl
  | succ fuel =>
    cases d with
    | zero => right; rfl
    | succ d => left; rfl

/-- A scalar slot whose reference resolves to a complete value can be
read, with or without the elements of a list, without changing the
store. -/
theorem readScalarSlot {m : Machine} {b : Binding} {t : Ty} {w : Value}
    (slot : slotAt m b [] = some w) (typed : ScalarValue t w) (elements : Bool := true) :
    (readRef b.ref elements).run m = (.ok w, m) := by
  unfold slotAt at slot
  cases root : m.store[b.ref.loc]? with
  | none => simp [root] at slot
  | some v =>
    simp [root] at slot
    have access : (inspectRef b.ref).run m = (.ok w, m) := by
      have state : (get : StepM Machine) m = (.ok m, m) := rfl
      simp [inspectRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, root, Value.part_get slot]
      rfl
    change inspectRef b.ref m = _ at access
    simp [readRef, bind, ExceptT.bind, StateT.bind, access, ExceptT.bindCont]
    cases typed <;> cases elements <;> rfl

end MojoGrimoire.Soundness
