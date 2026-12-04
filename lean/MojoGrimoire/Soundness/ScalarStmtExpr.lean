import MojoGrimoire.Soundness.ScalarCheckExpr

/-! The three expression checks used in scalar statements. A condition
requires Bool, a print accepts either scalar, and an initializer checks
the declared type. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads ScalarCheck

namespace ScalarCheck

theorem expectScalar {s : Check.State} (target : Ty) {t : Ty} (scalar : t = .int ∨ t = .bool)
    (fit : Fit) : CheckReads (expectArg fit target t) s (fun _ => t = target) := by
  rcases scalar with rfl | rfl <;> cases target <;> first | exact CheckReads.pure _ rfl | exact fail _

theorem copyLastReads {α : Type} {x : CheckM α} {s : Check.State} {P}
    (h : CheckReads x s P) : CheckReads (copyLast x) s P := by
  unfold copyLast
  apply catchAll h
  intro err
  cases err <;> try exact fail _
  rename_i t
  change CheckReads (do
    modify ({ · with copyChecks := false })
    discard x
    throw (CheckError.implicitCopy t)) s P
  have reset : (modify ({ · with copyChecks := false }) : CheckM Unit).run s =
      .ok ((), {s with copyChecks := false}) := rfl
  intro a s' ok
  rw [ScalarCheck.bindOk _ reset] at ok
  change ((discard x : CheckM Unit) {s with copyChecks := false}).bind _ = _ at ok
  cases hx : (discard x : CheckM Unit) {s with copyChecks := false} with
  | error e => simp [hx, Except.bind] at ok
  | ok pair => rw [hx] at ok; cases pair; contradiction

end ScalarCheck

/-- A successful condition check derives the condition at Bool. -/
theorem checkedScalarCond {prog : Program} {s : Check.State} {e : Expr}
    (phase : s.phase = .flow) (reachable : s.live = true) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : ∀ v ∈ s.vars, v.access = .owned ∧ (v.ty = .int ∨ v.ty = .bool))
    (scalar : scalarExpr e = true) :
    CheckReads (checkCond prog e) s (fun _ => ScalarTyped s.vars e .bool) := by
  unfold checkCond
  apply CheckReads.bind (checkedScalarExpr phase reachable noTemps locals scalar false)
  intro t typed
  have required : CheckReads (expect .bool t) s (fun _ => ScalarTyped s.vars e .bool) :=
    (expectScalar .bool typed.scalar .call).weaken (fun _ same => same ▸ typed)
  dsimp only
  split
  · exact CheckReads.bind (CheckReads.rejectFolded _) (fun _ _ => required)
  · exact required

/-- A successful check of a scalar print argument derives its type. -/
theorem checkedScalarPrintArg {prog : Program} {s : Check.State} {e : Expr}
    (phase : s.phase = .flow) (reachable : s.live = true) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : ∀ v ∈ s.vars, v.access = .owned ∧ (v.ty = .int ∨ v.ty = .bool))
    (scalar : scalarExpr e = true) :
    CheckReads (checkPrintArg prog e) s (fun _ => ∃ t, ScalarTyped s.vars e t) := by
  have check := checkedScalarExpr (prog := prog) phase reachable noTemps locals scalar true
  have printResult {act : CheckM Ty} (read : CheckReads act s (ScalarTyped s.vars e)) :
      CheckReads (do let t ← act; unless printable t do throw (CheckError.notPrintable t)) s
        (fun _ => ∃ t, ScalarTyped s.vars e t) := by
    apply CheckReads.bind read
    intro t typed
    split
    · exact CheckReads.pure _ ⟨_, typed⟩
    · exact fail _
  cases e using scalarExpr.induct with
  | case1 | case2 | case4 | case5 =>
    rw [checkPrintArg] <;> try (solve | simp)
    rw [scalarExprModes prog scalar]
    exact printResult check
  | case3 x =>
    rw [checkPrintArg, indicesOf_var, pure_bind] <;> try (solve | simp)
    rw [scalarCheckVariableRead] at check
    exact printResult check
  | case6 => rw [scalarExpr] at scalar <;> (first | contradiction | assumption)

/-- A successful scalar initializer check derives the expression at its
declared target type. -/
theorem checkedScalarInitValue {prog : Program} {s : Check.State} {e : Expr} (target : Ty)
    (phase : s.phase = .flow) (reachable : s.live = true) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : ∀ v ∈ s.vars, v.access = .owned ∧ (v.ty = .int ∨ v.ty = .bool))
    (scalar : scalarExpr e = true) :
    CheckReads (checkInitValue prog target e (checkExpr prog e)) s
      (fun _ => ScalarTyped s.vars e target) := by
  have check := checkedScalarExpr (prog := prog) phase reachable noTemps locals scalar false
  have ordinary : CheckReads (misfitFirst e .call target fun r =>
      if r then checkExprAs prog true e else checkExpr prog e) s (fun _ => ScalarTyped s.vars e target) := by
    apply copyLastReads
    unfold resultCopyLast
    apply CheckReads.bind (P := ScalarTyped s.vars e)
    · apply catchAll check
      intro err
      cases e <;> first | (solve | cases scalar) |
        (simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact fail _)
    · intro t typed
      exact (expectScalar target typed.scalar .call).weaken (fun _ same => same ▸ typed)
  cases e using scalarExpr.induct with
  | case1 | case2 | case3 | case4 | case5 =>
    exact CheckReads.typedFirst _ ordinary
  | case6 => rw [scalarExpr] at scalar <;> (first | contradiction | assumption)

end MojoGrimoire.Soundness
