import MojoGrimoire.Soundness.ScalarUnaryCheck

/-! A scalar binary operator may pass its right operand as a read
argument and may recheck variable locations after both operands have
been checked. These checks use the frame of the original expression,
whatever changes the operands recorded. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads

namespace ScalarCheck

theorem recheckBoth {prog : Program} {P : List (Name × Ty)} {s : Check.State} {a b : Expr} (ka kb : Nat)
    (fragment : StructFunctions prog) (ha : fieldArg prog P a = true) (hb : fieldArg prog P b = true) :
    CheckReads (recheckPlaces prog [a,b] [ka,kb]) s (fun _ => True) := by
  simp only [Check.recheckPlaces_eq, List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil,
    scalarLateLocs fragment ha, scalarLateLocs fragment hb, pure_bind]
  exact recheckLocsReads prog s _

theorem recheckNoLiterals {prog : Program} {P : List (Name × Ty)} {s : Check.State} {a b : Expr}
    (ha : fieldArg prog P a = true) (hb : fieldArg prog P b = true) (ka kb : Nat) :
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
  · rcases value with rfl | rfl | rfl <;> exact ok

/-- After both scalar operands have been accepted, at any marks, success
of the final binary check derives the ordinary binary typing rule. -/
theorem scalarCheckedBinary {prog : Program} {P : List (Name × Ty)} {s : Check.State} {op : BinOp} {a b : Expr}
    {ta tb : Ty} (ka kb : Nat) (fragment : StructFunctions prog) (ha : fieldExpr prog P a = true)
    (hb : fieldExpr prog P b = true) (da : ScalarTypedAs prog (Strict s) s.vars a ta) (db : ScalarTypedAs prog (Strict s) s.vars b tb) :
    CheckReads (checkedBinaryTy prog op a b ta tb ka kb) s
      (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) := by
  have result : CheckReads (Check.lift (methodBinaryTy prog op ta tb)) s
      (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) :=
    (CheckReads.lift s _).weaken fun _ ok => .binary da db (fieldExpr_notConstruct ha)
      (fieldExpr_notConstruct hb) (binaryTyOfMethod (da.valueTy (fieldExpr_notConstruct ha)) ok)
  unfold checkedBinaryTy
  rcases hbt : boolTest b with _ | ⟨st, e⟩ <;>
    first | simp only [testOperand_none (boolTest_free (fieldArg_of_expr hb) hbt)] | skip
  all_goals
    split
    · repeat' first
        | exact result
        | exact CheckReads.bind (CheckReads.rejectFolded _) (fun _ _ => result)
        | rw [pure_bind]
        | split
    · apply CheckReads.bind (recheckBoth (s := s) ka kb fragment (fieldArg_of_expr ha) (fieldArg_of_expr hb))
      intro _ _
      apply CheckReads.bind result
      intro t typed
      apply CheckReads.bind (recheckNoLiterals (fieldArg_of_expr ha) (fieldArg_of_expr hb) _ _)
      intro _ _; exact CheckReads.pure _ typed

end ScalarCheck
end MojoGrimoire.Soundness
