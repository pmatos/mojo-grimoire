import MojoGrimoire.Soundness.ScalarCheckExpr

/-! The three expression checks used in scalar statements. A condition
requires Bool, a print accepts either scalar, and an initializer checks
the declared type. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads ScalarCheck

namespace ScalarCheck

theorem expectScalar {s : Check.State} (target : Ty) {t : Ty} (value : ValueTy t)
    (fit : Fit) : CheckReads (expectArg fit target t) s (fun _ => t = target) := by
  rcases value with rfl | rfl | rfl <;> cases target <;> first | exact CheckReads.pure _ rfl | exact fail _

end ScalarCheck

/-- A successful condition check derives the condition at Bool. -/
theorem checkedScalarCond {prog : Program} {s : Check.State} {e : Expr}
    (mode : ScalarMode s) (fragment : ScalarFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : ∀ v ∈ s.vars, v.access = .owned ∧ (v.ty = .int ∨ v.ty = .bool))
    (scalar : scalarExpr e = true) :
    CheckReads (checkCond prog e) s (fun _ => ScalarTypedAs prog (Strict s) s.vars e .bool) := by
  unfold checkCond
  apply CheckReads.bind (checkedScalarExpr mode fragment noTemps locals scalar false)
  intro t typed
  have required : CheckReads (expect .bool t) s (fun _ => ScalarTypedAs prog (Strict s) s.vars e .bool) :=
    (expectScalar .bool typed.valueTy .call).weaken (fun _ same => same ▸ typed)
  dsimp only
  split
  · exact CheckReads.bind (CheckReads.rejectFolded _) (fun _ _ => required)
  · exact required

/-- A successful check of a scalar print argument derives its type. -/
theorem checkedScalarPrintArg {prog : Program} {s : Check.State} {e : Expr}
    (mode : ScalarMode s) (fragment : ScalarFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : ∀ v ∈ s.vars, v.access = .owned ∧ (v.ty = .int ∨ v.ty = .bool))
    (scalar : scalarExpr e = true) :
    CheckReads (checkPrintArg prog e) s
      (fun _ => ∃ t, ScalarTypedAs prog (Strict s) s.vars e t ∧ (t = .int ∨ t = .bool)) := by
  have check := checkedScalarExpr mode fragment noTemps locals scalar true
  have printResult {act : CheckM Ty} (read : CheckReads act s (ScalarTypedAs prog (Strict s) s.vars e)) :
      CheckReads (do let t ← act; unless printable t do throw (CheckError.notPrintable t)) s
        (fun _ => ∃ t, ScalarTypedAs prog (Strict s) s.vars e t ∧ (t = .int ∨ t = .bool)) := by
    apply CheckReads.bind read
    intro t typed
    split
    · rename_i shown
      refine CheckReads.pure _ ⟨_, typed, ?_⟩
      rcases typed.valueTy with h | h | h <;> subst h <;> simp_all [printable]
    · exact fail _
  cases e using scalarExpr.induct with
  | case1 | case2 | case4 | case5 | case6 =>
    rw [checkPrintArg] <;> try (solve | simp)
    rw [scalarExprModes fragment.1 scalar]
    exact printResult check
  | case3 x =>
    rw [checkPrintArg, indicesOf_var, pure_bind] <;> try (solve | simp)
    rw [scalarCheckVariableRead] at check
    exact printResult check
  | case7 => rw [scalarExpr] at scalar <;> (first | contradiction | assumption)

/-- A successful scalar initializer check derives the expression at its
declared target type. -/
theorem checkedScalarInitValue {prog : Program} {s : Check.State} {e : Expr} (target : Ty)
    (mode : ScalarMode s) (fragment : ScalarFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : ∀ v ∈ s.vars, v.access = .owned ∧ (v.ty = .int ∨ v.ty = .bool))
    (scalar : scalarExpr e = true) :
    CheckReads (checkInitValue prog target e (checkExpr prog e)) s
      (fun _ => ScalarTypedAs prog (Strict s) s.vars e target) := by
  have check := checkedScalarExpr mode fragment noTemps locals scalar false
  have ordinary : CheckReads (misfitFirst e .call target fun r =>
      if r then checkExprAs prog true e else checkExpr prog e) s (fun _ => ScalarTypedAs prog (Strict s) s.vars e target) := by
    apply CheckReads.copyLast
    unfold resultCopyLast
    apply CheckReads.bind (P := ScalarTypedAs prog (Strict s) s.vars e)
    · apply catchAll check
      intro err
      cases e <;> first
        | (solve | cases scalar)
        | (simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact fail _)
        | (simp only [pure_bind, ↓reduceIte]
           repeat' first | exact fail _ | (apply CheckReads.afterAny; intro _ _) | split)
    · intro t typed
      exact (expectScalar target typed.valueTy .call).weaken (fun _ same => same ▸ typed)
  cases e using scalarExpr.induct with
  | case1 | case2 | case3 | case4 | case5 | case6 =>
    exact CheckReads.typedFirst _ ordinary
  | case7 => rw [scalarExpr] at scalar <;> (first | contradiction | assumption)

end MojoGrimoire.Soundness
