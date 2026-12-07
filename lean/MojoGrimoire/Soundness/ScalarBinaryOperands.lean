import MojoGrimoire.Soundness.ScalarUnaryCheck

/-! A scalar binary operator may pass its right operand as a read
argument and may recheck variable locations after both operands have
been checked. These checks use the frame of the original expression,
whatever changes the operands recorded. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads

namespace ScalarCheck

theorem recheckBoth {prog : Program} {s : Check.State} {a b : Expr} (ka kb : Nat)
    (fragment : ScalarFunctions prog) (fa : callsFree prog a = true) (fb : callsFree prog b = true)
    (ha : scalarExpr a = true) (hb : scalarExpr b = true)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access)
    (va : CheckReads (checkExprAs prog true a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (vb : CheckReads (checkExprAs prog true b) s (ScalarTypedAs prog (Strict s) s.vars b)) :
    CheckReads (recheckPlaces prog [a,b] [ka,kb]) s (fun _ => True) := by
  simp only [recheckPlaces, List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil,
    scalarLateLocs fragment fa ha, scalarLateLocs fragment fb hb, pure_bind, recheckLocs, List.forM_eq_forM, List.forM_cons, List.forM_nil]
  apply CheckReads.bind (recheckOne ka ha locals va)
  intro _ _
  apply CheckReads.bind (recheckOne kb hb locals vb)
  intro _ _; exact CheckReads.pure _ trivial

theorem recheckNoLiterals {prog : Program} {s : Check.State} {a b : Expr}
    (ha : scalarExpr a = true) (hb : scalarExpr b = true) (ka kb : Nat) :
    CheckReads (recheckLiterals prog [a,b] [ka,kb]) s (fun _ => True) := by
  simp only [recheckLiterals, scalarLiteralLocs ha, scalarLiteralLocs hb, pure_bind]
  exact CheckReads.pure _ trivial

theorem binaryTyOfMethod {prog : Program} {op : BinOp} {ta tb t : Ty}
    (value : ValueTy ta) (ok : methodBinaryTy prog op ta tb = .ok t) :
    binaryTy op ta tb = .ok t := by
  unfold methodBinaryTy at ok
  split at ok
  · contradiction
  · rcases value with rfl | rfl | rfl <;> exact ok

/-- After both scalar operands have been accepted, at any marks, success
of the final binary check derives the ordinary binary typing rule. -/
theorem scalarCheckedBinary {prog : Program} {s : Check.State} {op : BinOp} {a b : Expr} {ta tb : Ty}
    (ka kb : Nat) (fragment : ScalarFunctions prog) (fa : callsFree prog a = true)
    (fb : callsFree prog b = true) (ha : scalarExpr a = true) (hb : scalarExpr b = true)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access)
    (va : CheckReads (checkExprAs prog true a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (vb : CheckReads (checkExprAs prog true b) s (ScalarTypedAs prog (Strict s) s.vars b))
    (da : ScalarTypedAs prog (Strict s) s.vars a ta) (db : ScalarTypedAs prog (Strict s) s.vars b tb) :
    CheckReads (checkedBinaryTy prog op a b ta tb ka kb) s
      (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) := by
  have result : CheckReads (Check.lift (methodBinaryTy prog op ta tb)) s
      (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) :=
    (CheckReads.lift s _).weaken fun _ ok => .binary da db (binaryTyOfMethod da.valueTy ok)
  unfold checkedBinaryTy
  rcases hbt : boolTest b with _ | ⟨st, e⟩ <;>
    first | simp only [testOperand_none (boolTest_free fb hbt)] | skip
  all_goals
    split
    · repeat' first
        | exact result
        | exact CheckReads.bind (CheckReads.rejectFolded _) (fun _ _ => result)
        | rw [pure_bind]
        | split
    · apply CheckReads.bind (recheckBoth ka kb fragment fa fb ha hb locals va vb)
      intro _ _
      apply CheckReads.bind result
      intro t typed
      apply CheckReads.bind (recheckNoLiterals ha hb _ _)
      intro _ _; exact CheckReads.pure _ typed

end ScalarCheck
end MojoGrimoire.Soundness
