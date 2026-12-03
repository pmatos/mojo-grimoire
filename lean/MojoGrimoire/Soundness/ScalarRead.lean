import MojoGrimoire.Soundness.Frame
import MojoGrimoire.Soundness.ScalarOperators

/-!
Scalar literals and variable reads in the executable evaluator, including
exhaustion of either of its finite budgets.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A read-only computation returns the value `w` with its input machine
unchanged, or exhausts its fuel or depth budget. -/
def ReadsAs {α : Type} (act : EvalM α) (m : Machine) (w : α) : Prop :=
  (act.run m = (.ok w, m)) ∨ (act.run m).1 = .error (.error .outOfFuel)

/-- An integer literal gives its own value at every fuel and depth budget. -/
theorem readInt (prog : Program) (fuel : Nat) (env : Env) (n : Int) (m : Machine) :
    ReadsAs (evalExpr prog fuel env (.int n)) m (.int n) := by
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
read without changing the store. -/
theorem readScalarSlot {m : Machine} {b : Binding} {t : Ty} {w : Value}
    (slot : slotAt m b [] = some w) (typed : ScalarValue t w) :
    (readRef b.ref).run m = (.ok w, m) := by
  unfold slotAt at slot
  cases root : m.store[b.ref.loc]? with
  | none => simp [root] at slot
  | some v =>
    simp [root] at slot
    have access : (inspectRef b.ref).run m = (.ok w, m) := by
      have state : (get : EvalM Machine) m = (.ok m, m) := rfl
      simp [inspectRef, bind, ExceptT.bind, StateT.bind, state, ExceptT.bindCont, root, slot]
      rfl
    change inspectRef b.ref m = _ at access
    simp [readRef, bind, ExceptT.bind, StateT.bind, access, ExceptT.bindCont]
    cases typed <;> rfl

/-- Reading a definitely initialized scalar variable returns a value of
its checked type, for every fuel and depth budget. -/
theorem readVariable {prog live s env m} (agree : FrameAgrees prog live s env m)
    {v : VarState} (mem : v ∈ s.vars) (use : live v.name [])
    (scalar : v.ty = .int ∨ v.ty = .bool) (init : initialized v.uninit [] = true)
    (fuel : Nat) :
    ∃ w, ScalarValue v.ty w ∧ ReadsAs (evalExpr prog fuel env (.place (.var v.name))) m w := by
  have known : partTy prog v.ty [] ≠ .unknown := by
    rcases scalar with h | h <;> simp [partTy, h]
  obtain ⟨b, w, name, slot, typed⟩ := agree.read mem use known init
  have type : ScalarValue v.ty w := by
    change ValueAt prog v.ty w at typed
    rcases scalar with h | h <;> rw [h] at typed ⊢ <;> cases typed <;> constructor
  refine ⟨w, type, ?_⟩
  have lookup : lookupVar env v.name = pure b.ref := by simp [lookupVar, name]
  obtain ⟨store, output, d⟩ := m
  have read (k : Nat) :
      (readRef b.ref true).run ⟨store, output, k⟩ = (.ok w, ⟨store, output, k⟩) :=
    readScalarSlot (m := ⟨store, output, k⟩) slot type
  cases fuel with
  | zero => right; rfl
  | succ fuel =>
    cases d with
    | zero => right; rfl
    | succ d =>
      cases fuel with
      | zero => right; rfl
      | succ fuel =>
        cases d with
        | zero => right; rfl
        | succ d =>
          left
          simp only [evalExpr, placeRef, lookup]
          exact congrArg (fun (p : Except Signal Value × Machine) =>
            match p with
            | (a, state) => ExceptT.bindCont (fun value => do
                modify fun m : Machine => { m with depth := m.depth + 1 }
                pure value : Value → EvalM Value) a state) (read (d + 1))

end MojoGrimoire.Soundness
