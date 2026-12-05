import MojoGrimoire.Soundness.ScalarUnaryCheck

/-! A scalar binary operator may pass its right operand as a read
argument and may recheck variable locations after both operands have
been checked. These checks use the frame and mark of the original
expression. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads

namespace ScalarCheck

theorem scalarCheckVariableRead (prog : Program) (x : Name) :
    checkExprAs prog true (.place (.var x)) = readPlace prog (.var x) := by
  rw [checkExprAs, indicesOf_var, pure_bind]
  rfl

/-- The only late location of a scalar expression is its top-level variable. -/
def scalarPlaces : Expr → List Place
  | .place p => [p]
  | _ => []

theorem scalarLateLocs {prog : Program} (fragment : ScalarFunctions prog) {e : Expr}
    (scalar : scalarExpr e = true) : lateLocs prog e = pure (scalarPlaces e) := by
  cases e <;> first | rfl | (solve | cases scalar) |
    (simp only [lateLocs, locsOf, locOf, locOfAs, scalarPlaces]; rfl) | skip
  rename_i f args
  cases args with
  | nil => exact lateLocs_call fragment f
  | cons => cases scalar

theorem markReads (s : Check.State) : CheckReads mark s (· = s.changes.length) :=
  CheckReads.bind (get s) (fun _ st => st ▸ CheckReads.pure _ rfl)

theorem expectInt {s : Check.State} (fit : Fit) {t : Ty}
    (value : ValueTy t) : CheckReads (expectArg fit .int t) s (fun _ => t = .int) := by
  rcases value with rfl | rfl | rfl
  · exact CheckReads.pure _ rfl
  · exact fail _
  · exact fail _

theorem resultCopyReads {prog : Program} {s : Check.State} {b : Expr}
    (fragment : ScalarFunctions prog) (scalar : scalarExpr b = true) (fit : Fit)
    (value : CheckReads (checkExprAs prog false b) s (ScalarTypedAs prog (Strict s) s.vars b)) :
    CheckReads (resultCopyLast b fit .int (checkExprAs prog · b) (returnsRef prog b)) s
      (fun _ => ScalarTypedAs prog (Strict s) s.vars b .int) := by
  unfold resultCopyLast
  rw [scalarReturnsRef fragment scalar]
  apply CheckReads.bind (P := ScalarTypedAs prog (Strict s) s.vars b)
  · apply catchAll value
    intro err
    cases b <;> first
      | (solve | cases scalar)
      | (simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact fail _)
      | (split <;> (try simp only [pure_bind, Bool.false_eq_true, ↓reduceIte]) <;> exact fail _)
  · intro t typed
    exact (expectInt fit typed.valueTy).weaken (fun _ ht => ht ▸ typed)

/-- The integer-literal overload receives the right operand as a read
argument of type Int. This also covers a place, which the checker passes
directly without calling the ordinary expression checker. -/
theorem scalarIntArgument {prog : Program} {s : Check.State} {b : Expr}
    (fragment : ScalarFunctions prog) (scalar : scalarExpr b = true) (methodName callee : Name)
    (value : ∀ ref, CheckReads (checkExprAs prog ref b) s (ScalarTypedAs prog (Strict s) s.vars b)) :
    CheckReads (checkArg prog (.overload methodName) callee ⟨.read, "rhs", .int⟩ .operand b) s (fun _ => ScalarTypedAs prog (Strict s) s.vars b .int) := by
  have takeValue (arg : checkArg prog (.overload methodName) callee ⟨.read, "rhs", .int⟩ .operand b = do
        resultCopyLast b (.overload methodName) .int (checkExprAs prog · b) (returnsRef prog b)
        let k ← mark
        pure (← lateLocs prog b, k)) :
      CheckReads (checkArg prog (.overload methodName) callee ⟨.read, "rhs", .int⟩ .operand b) s (fun _ => ScalarTypedAs prog (Strict s) s.vars b .int) := by
    rw [arg]
    apply CheckReads.bind (resultCopyReads fragment scalar (.overload methodName) (value false))
    intro _ typed
    apply CheckReads.bind (markReads s)
    intro k _
    rw [scalarLateLocs fragment scalar, pure_bind]
    exact CheckReads.pure _ typed
  cases b using scalarExpr.induct with
  | case1 | case2 | case4 | case5 | case6 =>
    apply takeValue
    rw [checkArg] <;> try (solve | simp)
    simp only [passExprArg, passedByValue, byValueIn, Ty.byValue, pure_bind, scalarExprModes fragment.1 scalar]
    rfl
  | case3 x =>
    have read := value true
    rw [scalarCheckVariableRead] at read
    rw [checkArg]
    simp only [indicesOf_var, pure_bind, passPlace, bind_assoc]
    change CheckReads (do
      expectArg (.overload methodName) .int (← readPlace prog (.var x))
      pure ([Place.var x], ← mark)) s _
    apply CheckReads.bind read
    intro t typed
    apply CheckReads.bind (expectInt (.overload methodName) typed.valueTy)
    rintro _ rfl
    apply CheckReads.bind (markReads s)
    intro _ _; exact CheckReads.pure _ typed
  | case7 => rw [scalarExpr] at scalar <;> (first | contradiction | assumption)

theorem unchangedAtMark (prog : Program) (s : Check.State) (p : Place) :
    CheckReads (requireUnchanged prog p s.changes.length) s (fun _ => True) := by
  unfold requireUnchanged
  apply CheckReads.bind (get s)
  rintro now rfl
  simp only [List.drop_length, List.isEmpty_nil, ↓reduceIte]
  exact CheckReads.pure _ trivial

theorem recheckOne {prog : Program} {s : Check.State} {e : Expr}
    (scalar : scalarExpr e = true)
    (value : CheckReads (checkExprAs prog true e) s (ScalarTypedAs prog (Strict s) s.vars e)) :
    CheckReads ((scalarPlaces e).forM fun p => do
      let _ ← readPlace prog p
      requireUnchanged prog p s.changes.length) s (fun _ => True) := by
  cases e using scalarExpr.induct with
  | case1 | case2 | case4 | case5 | case6 => exact CheckReads.pure _ trivial
  | case3 x =>
    rw [scalarCheckVariableRead] at value
    simp only [scalarPlaces, List.forM_eq_forM, List.forM_cons, List.forM_nil, bind_assoc]
    apply CheckReads.bind value
    intro _ _
    apply CheckReads.bind (unchangedAtMark prog s _)
    intro _ _; exact CheckReads.pure _ trivial
  | case7 => rw [scalarExpr] at scalar <;> (first | contradiction | assumption)

theorem recheckBoth {prog : Program} {s : Check.State} {a b : Expr}
    (fragment : ScalarFunctions prog) (ha : scalarExpr a = true) (hb : scalarExpr b = true)
    (va : CheckReads (checkExprAs prog true a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (vb : CheckReads (checkExprAs prog true b) s (ScalarTypedAs prog (Strict s) s.vars b)) :
    CheckReads (recheckPlaces prog [a,b] [s.changes.length,s.changes.length]) s (fun _ => True) := by
  simp only [recheckPlaces, List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil,
    scalarLateLocs fragment ha, scalarLateLocs fragment hb, pure_bind, recheckLocs, List.forM_eq_forM, List.forM_cons, List.forM_nil]
  apply CheckReads.bind (recheckOne ha va)
  intro _ _
  apply CheckReads.bind (recheckOne hb vb)
  intro _ _; exact CheckReads.pure _ trivial

theorem scalarLiteralLocs {e : Expr} (he : scalarExpr e = true) (prog : Program) :
    literalLocs prog e = pure [] := by cases e <;> first | rfl | cases he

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

/-- After both scalar operands have been accepted at the same mark, success
of the final binary check derives the ordinary binary typing rule. -/
theorem scalarCheckedBinary {prog : Program} {s : Check.State} {op : BinOp} {a b : Expr} {ta tb : Ty}
    (fragment : ScalarFunctions prog) (ha : scalarExpr a = true) (hb : scalarExpr b = true)
    (va : CheckReads (checkExprAs prog true a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (vb : CheckReads (checkExprAs prog true b) s (ScalarTypedAs prog (Strict s) s.vars b))
    (da : ScalarTypedAs prog (Strict s) s.vars a ta) (db : ScalarTypedAs prog (Strict s) s.vars b tb) :
    CheckReads (checkedBinaryTy prog op a b ta tb s.changes.length s.changes.length) s
      (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) := by
  have result : CheckReads (Check.lift (methodBinaryTy prog op ta tb)) s
      (ScalarTypedAs prog (Strict s) s.vars (.binary op a b)) :=
    (CheckReads.lift s _).weaken fun _ ok => .binary da db (binaryTyOfMethod da.valueTy ok)
  unfold checkedBinaryTy
  rw [scalarBoolTest hb]
  dsimp only
  split
  · repeat' first
      | exact result
      | exact CheckReads.bind (CheckReads.rejectFolded _) (fun _ _ => result)
      | split
  · apply CheckReads.bind (recheckBoth fragment ha hb va vb)
    intro _ _
    apply CheckReads.bind result
    intro t typed
    apply CheckReads.bind (recheckNoLiterals ha hb _ _)
    intro _ _; exact CheckReads.pure _ typed

end ScalarCheck
end MojoGrimoire.Soundness
