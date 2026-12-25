import MojoGrimoireProofs.Check.KeepReads
import MojoGrimoireProofs.Check.KeepBranches

/-!
The tests of a struct operand of `and` and `or`, and the type of a binary
operation once both operands are checked, keep every variable record. A
same-type test passes the left operand again from the state the check of
that operand left, then sets back the state it started from.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

theorem resultIsBool_readonly (fd : FunDecl) : ReadOnly (testOperand.resultIsBool fd) := by
  unfold testOperand.resultIsBool
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (resultIsBool_readonly _).observed)

/-- The test of a struct operand ends in the state it started from, once
it passes the operand again. -/
theorem testOperand_vars (prog : Program) (s : Name) (e : Expr) (isLeft : Bool)
    (pass : Option (Ty × State × State)) : SameVars (testOperand prog s e isLeft pass) := by
  unfold testOperand
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact testOperand_vars _ _ _ _ _)

theorem leftTest_vars (prog : Program) (op : BinOp) (a : Expr) (ta : Ty) (same : Bool)
    (before afterLeft : State) : SameVars (leftTest prog op a ta same before afterLeft) := by
  unfold leftTest
  keep_steps

theorem leftConvention_readonly (prog : Program) (same : Bool) (ta : Ty) :
    ReadOnly (leftConvention prog same ta) := by
  unfold leftConvention
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact leftTest_vars _ _ _ _ _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (leftConvention_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact checkedBinaryTy_vars _ _ _ _ _ _ _ _)

theorem zipWith_same {f : VarState → VarState → VarState} (same : ∀ v, f v v = v) :
    (vs : List VarState) → vs.zipWith f vs = vs :=
  fun vs => List.zipWith_self.trans (List.map_id'' same vs)

/-- Joining two states with the same variables keeps them, where an error can reach one of them. -/
theorem joinStates_vars {a b : State} (reached : (a.phantom && b.phantom) = false) (eq : a.vars = b.vars) :
    (joinStates a b).vars = b.vars := by
  unfold joinStates
  rw [reached]
  simp only [Bool.false_eq_true, ite_false]
  split
  · rfl
  split
  · exact eq
  · show List.zipWith _ a.vars b.vars = b.vars
    rw [eq]
    exact zipWith_same (fun v => by
      simp [joinMay_self, joinUninit_of_subset _ _ (fun _ h => h)]) _

/-- The lifetimes of the hidden cells of `and` and `or` with no drops of
its own and none in its right operand: both paths join to the variables
it started with, when its right operand keeps them. -/
theorem checkLogicTemps_vars (prog : Program) (op : BinOp) (lhs rhs : Expr) (checkRight : CheckM Ty)
    (right : SameVars checkRight) (clean : exprDrops rhs = []) :
    SameVars (checkLogicTemps prog op lhs rhs [] [] checkRight) := by
  intro s out a run
  have none : endDrops prog ([] : List Place) .noneType = pure .noneType := rfl
  unfold checkLogicTemps at run
  simp only [clean, List.append_nil, List.map_nil, List.isEmpty_nil, Bool.true_and,
    List.filter_nil, none] at run
  obtain ⟨before, mid, got, run⟩ := bind_success run
  cases got
  split at run
  · exact right _ _ _ run
  obtain ⟨_, mid, ended, run⟩ := bind_success run
  cases ended
  obtain ⟨short, mid, got, run⟩ := bind_success run
  cases got
  obtain ⟨_, mid, set, run⟩ := bind_success run
  cases set
  obtain ⟨_, mid, ended, run⟩ := bind_success run
  cases ended
  obtain ⟨t, mid, checked, run⟩ := bind_success run
  have reached : mid.phantom = s.phantom := right.phantom _ _ _ checked
  obtain ⟨after, mid', got, run⟩ := bind_success run
  cases got
  obtain ⟨_, last, set, run⟩ := bind_success run
  cases set
  cases run
  have live : mid.live = s.live := right.live _ _ _ checked
  cases quiet : s.phantom with
  | true => simp only [keptVars, reached, quiet, live, ite_true]
  | false =>
  have keep : mid.vars = s.vars := right.vars _ _ _ quiet checked
  refine keptVars_eq (reached.trans quiet) quiet ?_ live
  show List.zipWith _ mid.vars _ = s.vars
  rw [keep]
  cases lhs
  all_goals first
    | (show List.zipWith _ s.vars (joinStates mid s).vars = s.vars
       rw [joinStates_vars (by rw [quiet, Bool.and_false]) keep]
       exact zipWith_same (fun v => by simp) _)
    | (show List.zipWith _ s.vars (if (_ : Bool) = true then s else mid).vars = s.vars
       split
       · exact zipWith_same (fun v => by simp) _
       · rw [keep]; exact zipWith_same (fun v => by simp) _)

end MojoGrimoire.Check.Untouched
