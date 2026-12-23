import MojoGrimoireProofs.Check.ListPassing
import MojoGrimoireProofs.Soundness.ListDeclCheck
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

/-- Checking a read-only list argument types its elements at the
parameter's element type and records no place for the temporary.
The premise on each element is independent of the enclosing signature. -/
theorem checkListTemporary {prog : Program} {s : Check.State} {u : Ty} {es : List Expr}
    {P : List (Name × Ty)} (elem : u = .int ∨ u = .bool)
    (exprs : ∀ e ∈ es, opExpr prog P e = true)
    (each : ∀ e ∈ es, CheckReads (checkArg prog .call (typeName (.list u)) ⟨.owned, "value", u⟩ .operand e)
      s (fun l => ScalarTypedAs prog (Strict s) s.vars e u ∧ l.1 = ScalarCheck.scalarPlaces e))
    (callee name : Name) (t : Ty) :
    CheckReads (checkArg prog .call callee ⟨.read, name, .list t⟩ .call (.list (.list u) es)) s
      (fun l => u = t ∧ (∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) ∧ l.1 = []) := by
  have fields : ∀ e ∈ es, opArg prog P e = true := fun e mem => opArg_of_expr (exprs e mem)
  have clean := ScalarCheck.scalarGettersCleanup prog
    (opActuals_of_args ((opArgs_eq_all prog P es).trans (List.all_eq_true.mpr fields)) [])
  refine CheckReads.agrees ?_ (checkArg_readListLiteral prog callee name t elem clean)
  apply CheckReads.bind (ScalarCheck.checkedArguments
    (fun e _ => ScalarTypedAs prog (Strict s) s.vars e u) .call (typeName (.list u)) .operand
    es.length es.length (es.map fun _ => ⟨.owned, "value", u⟩) es ?_ ?_)
  · rintro ls ⟨-, typed, -⟩
    rw [literalElemLocs_scalar exprs ls]
    apply CheckReads.bind (ScalarCheck.recheckLocsReads prog s ls)
    intro _ _
    apply CheckReads.bind (ScalarCheck.expectSame .call (.list t) (.list u))
    intro _ same
    apply CheckReads.bind (ScalarCheck.markReads s)
    intro _ _
    refine CheckReads.pure _ ⟨Ty.list.inj same, fun e mem => ?_, rfl⟩
    obtain ⟨prm, hp⟩ := exists_zip_of_mem_left
      (ys := es.map fun _ => (⟨.owned, "value", u⟩ : Param)) (by simp) mem
    exact typed e prm hp
  · rintro e mem _ _ _ _ rfl
    have invalid := exprs _ mem
    simp [opExpr] at invalid
  · intro e prm mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip mem).2
    exact (each e (List.of_mem_zip mem).1).weaken fun _ ⟨typed, places⟩ =>
      ⟨typed, places, nofun, nofun⟩

/-- A list of scalar operands has no late getter, so the pending
temporary is read at the ordinary argument rank. -/
theorem listTemporary_rank {store : Array Value} {u : Ty} {os : List Operand}
    (typed : ∀ o ∈ os, OperandAt store u o) :
    Pending.rank (.temp (.literal os [])) = 2 := by
  have none : os.any Operand.hasGetter = false := by
    apply List.any_eq_false.mpr
    intro o mem
    cases typed o mem <;> simp [Operand.hasGetter]
  simp [Pending.rank, Operand.rank, Operand.hasGetter, none]

/-- The order of preparation at positive fuel. The only effects are
those of evaluating the operands left to right, one stack level down. -/
theorem prepareArg_listTemporary_order (prog : Program) (env : Env) (u : Ty) (es : List Expr)
    (fuel : Nat) (name : Name) (locate : Place → EvalM Ref) (result copyResult : Expr → EvalM Result) :
    let a := Expr.list (.list u) es
    let prm : Param := ⟨.read, name, .list u⟩
    (do
      let p ← prepareArg prog locate (evalOperand prog (fuel + 1) env) result copyResult prm a
      intElemArg prog env prm a p) = (do
        let o ← nested 1 do pure (Operand.literal (← es.mapM (evalOperand prog fuel env)) [])
        pure (.temp o)) := by
  have ref : passedByValue prog ⟨.read, name, .list u⟩ = false := by rfl
  dsimp only
  simp only [prepareArg, ref, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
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
      let p ← prepareArg prog locate (evalOperand prog fuel env) result copyResult prm a
      intElemArg prog env prm a p) m (fun p after =>
        Overwrites env m.store after.store ∧ ∃ os, p = .temp (.literal os []) ∧
          os.length = es.length ∧ ∀ o ∈ os, OperandAt after.store u o) := by
  cases fuel with
  | zero => exact fun _ => trivial
  | succ n =>
    dsimp only
    rw [prepareArg_listTemporary_order]
    have evaluated : RunsAs (do pure (Operand.literal (← es.mapM (evalOperand prog n env)) [])) m
        (fun o after => Overwrites env m.store after.store ∧ ∃ os, o = .literal os [] ∧
          os.length = es.length ∧ ∀ x ∈ os, OperandAt after.store u x) := by
      refine (operandsScalar (calls.mono (Nat.le_succ n)) es m frame typed
        (by rcases elem with h | h <;> simp [ValueTy, h])).bind ?_
      rintro os _ ⟨len, all, grown⟩
      exact RunsAs.pure ⟨grown, os, rfl, len, all⟩
    refine (evaluated.nested 1).bind ?_
    rintro _ _ ⟨grown, os, rfl, length, all⟩
    exact RunsAs.pure ⟨grown, os, rfl, length, all⟩

/-- Load the pending argument after the other expressions have run.
The list is copied from that later store into one new cell. The old
cells, output and available stack are unchanged on success. -/
theorem loadArg_listTemporary {prog : Program} {env : Env} {m : Machine} {store : Array Value}
    {u : Ty} {os : List Operand} (elem : u = .int ∨ u = .bool)
    (typed : ∀ o ∈ os, OperandAt store u o) (later : Overwrites env store m.store) (fuel : Nat) :
    let v := (Value.list ((os.map (operandValue m.store)).map Value.narrow)).narrow
    RunsAs (loadArg prog fuel env (.temp (.literal os []))) m (fun a after =>
      a = .temp ⟨m.store.size, []⟩ ∧ after = {m with store := m.store.push v} ∧
      LocalValue (.list u) v) := by
  cases fuel with
  | zero => exact fun _ => trivial
  | succ n =>
    rw [loadArg] <;> try (intros; contradiction)
    apply RunsAs.nested 1
    cases n with
    | zero => exact fun _ => trivial
    | succ k =>
      obtain ⟨read, value⟩ := readScalarLiteral prog k env m elem
        (fun o mem => (typed o mem).overwrite later)
      rw [loadOperand]
      apply ReadOnly.bindRuns (ReadOnly.nested 1 (read.bind
        ((dropEmptyRead prog k env m).bind
          (ReadOnly.pure (Value.list ((os.map (operandValue m.store)).map Value.narrow)) m))))
      exact fun _ => ⟨rfl, rfl, rfl, value.narrow⟩

end MojoGrimoire.Soundness
