import MojoGrimoireProofs.Check.ListPassing
import MojoGrimoireProofs.Soundness.ListDeclCheck
import MojoGrimoireProofs.Soundness.StructArgs
import MojoGrimoireProofs.Soundness.ListLiteral
import MojoGrimoireProofs.Soundness.StructArgument

/-!
The read-only list literal case for the mixed argument induction of
#36 step 4. Checking uses the scalar argument induction hypothesis for
each element. Preparation evaluates the operands now, leaving a pending
literal. Loading reads it in the later store, allocating a fresh cell.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A pending temporary is a literal, which is built before the other
arguments are read. -/
theorem listTemporary_rank (os : List Operand) (t : Option Ty) : Pending.rank (.temp (.literal os t [])) = 1 := rfl

/-- The order of preparation at positive fuel. The only effects are
those of evaluating the operands left to right, one stack level down. -/
theorem prepareArg_listTemporary_order (prog : Program) (env : Env) (u : Ty) (es : List Expr)
    (fuel : Nat) (name : Name) (locate : Place → EvalM Ref) (result copyResult : Expr → EvalM Result) :
    let a := Expr.list (.list u) es
    let prm : Param := ⟨.read, name, .list u⟩
    (do
      let p ← prepareArg prog env locate (evalOperand prog (fuel + 1) env) result copyResult prm a
      intElemArg prog env prm a p) = (do
        let o ← nested 1 do pure (Operand.literal (← operandsReleasing env (evalOperand prog fuel env · false) es) (literalTy prog env a) [])
        pure (.temp o)) := by
  have ref : passedByValue prog ⟨.read, name, .list u⟩ = false := by rfl
  dsimp only
  have plain : (Expr.list (.list u) es).asTransfer = .list (.list u) es := rfl
  simp only [prepareArg, Param.viewsLiteral, viewsList, plain, ref, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
  rw [evalOperand.eq_def]
  rfl

/-- Prepare the argument in evaluation order. The pending temporary
contains one operand per element, valid in the store left by the last
element, with no list allocated by the preparation itself. -/
theorem prepareArg_listTemporary {prog : Program} {vars : List VarState} {env : Env} {m : Machine}
    {building : Bool} {u : Ty} {es : List Expr} {fuel : Nat}
    (frame : ScalarFrame prog m.store vars env building) (elem : u = .int ∨ u = .bool)
    (typed : ∀ e ∈ es, ScalarTyped prog vars e u) (calls : SafeCalls prog fuel)
    (name : Name) (locate : Place → EvalM Ref) (result copyResult : Expr → EvalM Result) :
    let a := Expr.list (.list u) es
    let prm : Param := ⟨.read, name, .list u⟩
    RunsAs (do
      let p ← prepareArg prog env locate (evalOperand prog fuel env) result copyResult prm a
      intElemArg prog env prm a p) m (fun p after =>
        Overwrites env m.store after.store ∧ ∃ os t, p = .temp (.literal os t []) ∧
          os.length = es.length ∧ ∀ o ∈ os, OperandAt after.store u o) := by
  cases fuel with
  | zero => exact fun _ _ => ⟨trivial, nofun⟩
  | succ n =>
    dsimp only
    rw [prepareArg_listTemporary_order]
    have evaluated : RunsAs (do pure (Operand.literal (← operandsReleasing env (evalOperand prog n env · false) es) (literalTy prog env (.list (.list u) es)) [])) m
        (fun o after => Overwrites env m.store after.store ∧ ∃ os t, o = .literal os t [] ∧
          os.length = es.length ∧ ∀ x ∈ os, OperandAt after.store u x) := by
      refine (operandsScalar (calls.mono (Nat.le_succ n)) es m frame typed
        (by rcases elem with h | h <;> simp [ValueTy, h])).bind ?_
      rintro os _ ⟨len, all, grown⟩
      exact RunsAs.pure ⟨grown, os, _, rfl, len, all⟩
    refine (evaluated.nested 1).bind ?_
    rintro _ _ ⟨grown, os, t, rfl, length, all⟩
    exact RunsAs.pure ⟨grown, os, t, rfl, length, all⟩

/-- Load the pending argument after the other expressions have run.
The list is copied from that later store into one new cell. The old
cells, output and available stack are unchanged on success. -/
theorem loadArg_listTemporary {prog : Program} {env : Env} {m : Machine} {store : Array Value}
    {u : Ty} {os : List Operand} (elem : u = .int ∨ u = .bool)
    (typed : ∀ o ∈ os, OperandAt store u o) (later : Overwrites env store m.store) (t : Option Ty) (fuel : Nat) :
    let v := (Value.packed ((os.map (operandValue m.store)).map Value.narrow)).narrow
    RunsAs (loadArg prog fuel env (.temp (.literal os t []))) m (fun a after =>
      a = .temp ⟨m.store.size, []⟩ ∧ after = {m with store := m.store.push v} ∧
      LocalValue (.list u) v) := by
  cases fuel with
  | zero => exact fun _ _ => ⟨trivial, nofun⟩
  | succ n =>
    rw [loadArg] <;> try (intros; contradiction)
    apply RunsAs.nested 1
    cases n with
    | zero => exact fun _ _ => ⟨trivial, nofun⟩
    | succ k =>
      obtain ⟨read, value⟩ := readScalarLiteral prog k env t m elem
        (fun o mem => (typed o mem).overwrite later)
      simp only [loadArgWith]
      rw [loadOperand.eq_def]
      apply ReadOnly.bindRuns (ReadOnly.nested 1 (read.bind
        ((dropEmptyRead prog k env m).bind
          (ReadOnly.pure (Value.packed ((os.map (operandValue m.store)).map Value.narrow)) m))))
      exact fun _ writable => ⟨⟨rfl, rfl, writable⟩, rfl, rfl, value.narrow⟩

end MojoGrimoire.Soundness
