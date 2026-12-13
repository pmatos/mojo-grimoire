import MojoGrimoire.Soundness.ScalarCheckExpr

/-! The three expression checks used in scalar statements. A condition
requires Bool, a print accepts either scalar, and an initializer checks
the declared type. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads ScalarCheck

/-- A successful condition check derives the condition at Bool. -/
theorem checkedScalarCond {prog : Program} {s : Check.State} {e : Expr} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L R P s.vars)
    (h : opExpr prog P e = true) (avoid : opListUses prog L R e = true) :
    CheckReads (checkCond prog e) s (fun _ => ScalarTypedAs prog (Strict s) s.vars e .bool) := by
  unfold checkCond
  apply CheckReads.bind (checkedScalarExpr mode fragment noTemps locals h avoid false)
  intro t typed
  have required : CheckReads (expect .bool t) s (fun _ => ScalarTypedAs prog (Strict s) s.vars e .bool) :=
    (expectSame .call .bool _).weaken (fun _ same => same ▸ typed)
  dsimp only
  split
  · exact CheckReads.bind (CheckReads.rejectFolded _) (fun _ _ => required)
  · exact required

/-- A successful check of a scalar print argument derives its type. -/
theorem checkedScalarPrintArg {prog : Program} {s : Check.State} {e : Expr} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L R P s.vars)
    (h : opExpr prog P e = true) (avoid : opListUses prog L R e = true) :
    CheckReads (checkPrintArg prog e) s
      (fun _ => ∃ t, ScalarTypedAs prog (Strict s) s.vars e t ∧ (t = .int ∨ t = .bool)) := by
  have check := checkedScalarExpr mode fragment noTemps locals h avoid true
  have printResult {act : CheckM Ty} (read : CheckReads act s (ScalarTypedAs prog (Strict s) s.vars e)) :
      CheckReads (do let t ← act; unless printable t do throw (CheckError.notPrintable t)) s
        (fun _ => ∃ t, ScalarTypedAs prog (Strict s) s.vars e t ∧ (t = .int ∨ t = .bool)) := by
    apply CheckReads.bind read
    intro t typed
    split
    · rename_i shown
      refine CheckReads.pure _ ⟨_, typed, ?_⟩
      rcases typed.valueTy (opExpr_notConstruct h) with ht | ht | ht <;> subst ht <;> simp_all [Check.printable_int, Check.printable_bool, Check.printable_none]
    · exact fail _
  cases e
  case place p =>
    rw [Check.checkExprAs_place, Check.usePlace_true] at check
    rw [Check.checkPrintArg_place]
    simpa only [bind_assoc] using printResult check
  all_goals first
    | (simp [opExpr] at h; done)
    | (rw [Check.checkPrintArg_value prog (fun _ e => by cases e) (fun _ e => by cases e)
           (fun _ _ _ _ e => by cases e),
         scalarExprModes (opArg_of_expr h)]
       simpa only [unresolvedPrint, Bool.false_eq_true, ↓reduceIte] using printResult check)

/-- A successful scalar initializer check derives the expression at its
declared target type. -/
theorem checkedScalarInitValue {prog : Program} {s : Check.State} {e : Expr} {L R : List Name} {P : List (Name × Ty)}
    (target : Ty) (mode : ScalarMode s) (fragment : OpFunctions prog)
    (noTemps : s.vars.any (isTempName ·.name) = false) (locals : LocalVars L R P s.vars)
    (h : opExpr prog P e = true) (avoid : opListUses prog L R e = true) (asRef : Bool := false) :
    CheckReads (checkInitValue prog target e (checkExprAs prog asRef e)) s
      (fun _ => ScalarTypedAs prog (Strict s) s.vars e target) := by
  have check := checkedScalarExpr mode fragment noTemps locals h avoid asRef
  have ordinary : CheckReads (misfitFirst e .call target fun r =>
      if r then checkExprAs prog true e else checkExprAs prog asRef e) s (fun _ => ScalarTypedAs prog (Strict s) s.vars e target) := by
    exact CheckReads.copyLast (resultCopyRetry .call target _ _ check)
  cases e <;> first | (simp [opExpr] at h; done) | exact CheckReads.typedFirst _ ordinary

end MojoGrimoire.Soundness
