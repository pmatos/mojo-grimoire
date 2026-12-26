import MojoGrimoireProofs.Soundness.ScalarUnaryCheck

/-! A scalar binary operator may pass its right operand as a read
argument and may recheck variable locations after both operands have
been checked. These checks use the frame of the original expression,
whatever changes the operands recorded. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads

namespace ScalarCheck

/-- Checking again the places that operands are read from, at any marks,
reads the state. -/
theorem recheckAll (prog : Program) (s : Check.State) (es : List Expr) (ks : List Nat) :
    CheckReads (recheckPlaces prog es ks) s (fun _ => True) := by
  rw [Check.recheckPlaces_eq]
  exact CheckReads.bind (CheckReads.ofReadOnly (Check.CallInput.readonly_mapM _ (fun _ =>
    (Check.lateLocs_readonly prog _).bind fun _ => Check.CallInput.Preserves.pure _) _) _) fun _ _ => recheckLocsReads prog s _

theorem recheckNoLiterals {prog : Program} {P : List (Name × Ty)} {s : Check.State} {a b : Expr}
    (ha : opArg prog P a = true) (hb : opArg prog P b = true) (ka kb : Nat) :
    CheckReads (recheckLiterals prog [a,b] [ka,kb]) s (fun _ => True) := by
  rw [Check.recheckLiterals_cons prog a [b] ka [kb] (scalarLiteralLocs ha),
    Check.recheckLiterals_cons prog b [] kb [] (scalarLiteralLocs hb), Check.recheckLiterals_nil]
  exact CheckReads.pure (post := fun _ => True) _ trivial

theorem binaryTyOfMethod {prog : Program} {op : BinOp} {ta tb t : Ty}
    (value : ValueTy ta) (ok : methodBinaryTy prog op ta tb = .ok t) :
    binaryTy op ta tb = .ok t := by
  unfold methodBinaryTy at ok
  split at ok
  · contradiction
  · have none : (seqCompare op ta).isSome = false := by rcases value with rfl | rfl | rfl <;> rfl
    rw [none] at ok
    simp only [Bool.false_eq_true, ite_false] at ok
    split at ok
    · cases ok
    · exact ok

/-- No value of the scalar functions has the operator `@`. -/
theorem givenOfMethod {prog : Program} {op : BinOp} {ta tb t : Ty}
    (value : ValueTy ta) (ok : methodBinaryTy prog op ta tb = .ok t) : op ≠ .matMul := by
  rintro rfl
  rcases value with rfl | rfl | rfl <;> cases ok

/-- After both scalar operands have been accepted, at any marks, success
of the final binary check derives the ordinary binary typing rule. -/
theorem scalarCheckedBinary {prog : Program} {P : List (Name × Ty)} {s : Check.State} {op : BinOp} {a b : Expr}
    {ta tb : Ty} (ka kb : Nat) (ha : opExpr prog P a = true)
    (hb : opExpr prog P b = true) (da : ScalarTypedAs prog (Strict s) s.vars a ta) (db : ScalarTypedAs prog (Strict s) s.vars b tb) :
    CheckReads (checkedBinaryTy prog op a b ta tb ka kb) s
      (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) := by
  have result : CheckReads (Check.lift (methodBinaryTy prog op ta tb)) s
      (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) :=
    (CheckReads.lift s _).weaken fun _ ok => .binary da db (opExpr_notConstruct ha)
      (opExpr_notConstruct hb) (givenOfMethod (da.valueTy (opExpr_notConstruct ha)) ok)
      (binaryTyOfMethod (da.valueTy (opExpr_notConstruct ha)) ok)
  have named : CheckReads (Check.lift ((methodBinaryTy prog op ta tb).mapError (powerMisfit op ta))) s
      (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) := by
    cases typed : methodBinaryTy prog op ta tb with
    | error _ => exact (CheckReads.lift s _).weaken nofun
    | ok _ => simpa only [typed, Except.mapError] using result
  unfold checkedBinaryTy
  rcases hbt : boolTest b with _ | ⟨st, e⟩ <;>
    first | simp only [testOperand_none (boolTest_free (opArg_of_expr hb) hbt)] | skip
  all_goals
    split
    · repeat' first
        | exact result
        | rw [pure_bind]
        | split
    · apply CheckReads.bind (recheckAll prog s _ _)
      intro _ _
      apply CheckReads.bind named
      intro t typed
      apply CheckReads.bind (constraintReads _ s)
      intro _ _
      apply CheckReads.bind (recheckNoLiterals (opArg_of_expr ha) (opArg_of_expr hb) _ _)
      intro _ _; exact CheckReads.pure _ typed

end ScalarCheck
end MojoGrimoire.Soundness
