import MojoGrimoireProofs.Soundness.ScalarCleanup
import MojoGrimoireProofs.Soundness.ScalarScope

/-!
A `return` in a scalar body. It computes its value: an owned variable is
moved out of its cell, which is left blank, a `read` or `mut` parameter
is read, and any other expression is evaluated, and may call a function,
which overwrites the store. It then leaves the body with the value; each block
that it leaves destroys the variables (`Executes.unwindStep`). Each step changes only the cells of the body's variables.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- Moving the value out of a complete scalar local gives that value, and
changes only cells of the body's variables. -/
theorem takeScalar {m : Machine} {env : Env} {loc : Nat} {t : Ty} {w : Value} {conv : Option Conv} {ret}
    (bindings : CleanupBindings prog m.store env) (owners : Owners env) {entry : Name × Binding}
    (mem : entry ∈ named env) (binding : entry.2 = scalarBinding loc t conv)
    (slot : m.store[loc]? = some w) (typed : ScalarValue t w) :
    Executes (take (scalarBinding loc t).ref) m (fun v store => v = w ∧
      CleanupBindings prog store env ∧ Confined env env m.store store) ret := by
  have named : ∃ b ∈ named env, b.2.ref.loc = loc := ⟨entry, mem, by rw [binding]; rfl⟩
  have read : ReadOnly (readRef (scalarBinding loc t).ref) m w := by
    apply readSlot (t := t) _ typed
    simp [slotAt, scalarBinding, slot, Value.part]
  have cleared := bindings.clear owners mem (by rw [binding]; rfl)
    (by rw [binding]; exact (getElem?_eq_some_iff.mp slot).choose)
  rw [binding] at cleared
  simp only [take, lift_bind, lift_pure]
  apply read.bindExec
  change Executes (writeRef ⟨loc, []⟩ w.blank >>= fun _ => pure w) m _ ret
  apply (writeRoot slot w.blank).noReturn.bind
  intro _ state stored
  rw [typed.blank] at stored
  exact Executes.pure ⟨rfl, stored ▸ cleared, stored ▸ Confined.set .uninit named fun s fs eq => by
    rw [slot] at eq
    cases Option.some.inj eq
    cases typed⟩

/-- The value of `return e` for a scalar expression `e` of the type `t`. -/
theorem evalScalarReturn {prog : Program} {vars env m e t ret fuel}
    (frame : ScalarFrame prog m.store vars env) (typed : ScalarTyped prog vars e t) (valueTy : ValueTy t)
    (calls : SafeCalls prog fuel) :
    Executes (evalReturn prog fuel env e) m (fun r store => Returns t r ∧
      CleanupBindings prog store env ∧ Confined env env m.store store) ret := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    rw [evalReturn.eq_def]
    dsimp only
    apply Executes.nested 1
    unfold returnedValue
    split
    · rename_i x
      cases typed with
      | @var _ v found access scalar init =>
        have init := init trivial
        have mem := List.mem_of_find?_eq_some found
        have name : _ = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
        obtain ⟨loc, w, ⟨_, lookup⟩, slot, cell⟩ := frame.lookup mem access scalar
        have full := (cell.full init).toScalar scalar
        rw [name] at lookup
        have named : ∃ b ∈ named env, b.2.ref.loc = loc :=
          ⟨_, frame.bound mem (name ▸ lookup), by simp [varBinding]⟩
        simp only [lookup]
        by_cases owned : v.access = .owned
        · simp only [varBinding_owned owned, scalarBinding, ite_true]
          rw [varBinding_owned owned] at lookup
          apply (takeScalar frame.cleanupBindings frame.owners (frame.bound mem (name ▸ lookup)) rfl slot
            full).bind
          rintro v state ⟨hv, bindings, confined⟩
          subst hv
          exact (movedScalar full prog n _ _ state).bindExec
            (Executes.pure ⟨⟨v, rfl, full.valueOf⟩, bindings, confined⟩)
        · have free : (v.access == .owned) = false := cell.access.free owned
          simp only [varBinding, free, Bool.false_eq_true, ite_false]
          exact (readRoot slot full).bindExec ((copiedScalar full prog n _ m).bindExec (Executes.pure
            ⟨⟨_, rfl, full.valueOf⟩, frame.cleanupBindings, Confined.refl env m.store⟩))
      | refVar found access scalar init =>
        obtain ⟨b, w, loc, cell, bound, owned, -, at_, slot, root, -, -, typed⟩ := frame.refCell found access scalar
        have full := typed (init trivial w root)
        simp only [bound, owned, at_, Bool.false_eq_true, ite_false]
        exact (readRoot slot full).bindExec ((copiedScalar full prog n _ m).bindExec (Executes.pure
          ⟨⟨_, rfl, full.valueOf⟩, frame.cleanupBindings, Confined.refl env m.store⟩))
      | field _ _ _ notVar => exact absurd rfl (notVar x)
    · rw [typed.plain.1.standing typed.plain.2]
      apply ((frame.eval (calls.mono (Nat.le_succ n)) typed valueTy).value.mono (ret' := ret)
        (fun v store h => h) (fun _ _ h => h.elim)).bind
      rintro v s ⟨value, grown⟩
      rw [typed.plain.1.moved, pure_bind]
      exact Executes.pure ⟨⟨v, rfl, value⟩, (frame.overwrite grown).cleanupBindings,
        Confined.ofOverwrites grown⟩

/-- A `return` gives back a value of the body's result type `res`, and leaves
cells that the blocks around it can clean up. It never finishes, so any
description of the variables after it holds. -/
theorem RunsStmt.ret {prog : Program} {res : Ty} {vars after : List VarState} {value : Option Expr}
    (typed : ∀ e, value = some e → ScalarTyped prog vars e res) (valueTy : ValueTy res)
    (empty : value = none → res = .noneType) :
    RunsStmt prog res vars after false (.ret value) := by
  intro fuel env m calls frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    have made : (Stmt.ret value).unmade? = none := by
      cases value with
      | none => rfl
      | some e => simp [Stmt.unmade?, (typed e rfl).plain.1.unmade]
    rw [execStmt, made]
    apply Executes.nested 1
    dsimp only
    unfold returnStmt
    have finish : ∀ r (state : Machine), Returns res r ∧ CleanupBindings prog state.store env ∧
        Confined env env m.store state.store →
        Executes (throw (Signal.returned r) : EvalM Env) state
          (fun result store => false = true ∧ ScopePost prog vars after env m.store result store)
          (ReturnPost prog res env m.store) := by
      rintro r state ⟨returns, bindings, confined⟩
      exact Executes.returned ⟨returns, confined, bindings, frame.owners⟩
    cases value with
    | none =>
      dsimp only
      exact (Executes.pure (post := fun r store => Returns res r ∧ CleanupBindings prog store env ∧
        Confined env env m.store store) ⟨⟨.none, rfl, Or.inl ⟨rfl, empty rfl⟩⟩, frame.cleanupBindings,
        Confined.refl env m.store⟩).bind finish
    | some e =>
      dsimp only
      rw [ite_eq_right (by decide)]
      exact (evalScalarReturn frame (typed e rfl) valueTy (calls.mono (Nat.le_succ n))).bind finish

end MojoGrimoire.Soundness
