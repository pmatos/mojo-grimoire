import MojoGrimoireProofs.Soundness.ScalarCheckExpr
import MojoGrimoireProofs.Soundness.ScalarPrintOperand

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
    (expectBool _).weaken (fun _ same => same ▸ typed)
  dsimp only
  split
  · split
    · exact CheckReads.bind (CheckReads.fail _) fun _ (f : False) => f.elim
    · exact required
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
      CheckReads (do
          let t ← act
          unless printable prog t do throw (CheckError.notPrintable t)
          checkWriters prog t) s
        (fun _ => ∃ t, ScalarTypedAs prog (Strict s) s.vars e t ∧ (t = .int ∨ t = .bool)) := by
    apply CheckReads.bind read
    intro t typed
    split
    · next shown =>
      have scalar := printable_scalar typed shown
      rw [checkWriters_scalar prog scalar]
      exact CheckReads.pure _ ⟨_, typed, scalar⟩
    · exact fail _
  cases e
  case place p =>
    rw [Check.checkExprAs_placeRef] at check
    rw [Check.checkPrintArg_place]
    simpa only [bind_assoc] using printResult check
  all_goals first
    | (simp [opExpr] at h; done)
    | (rw [Check.checkPrintArg_value prog (fun _ e => by cases e) (fun _ e => by cases e)
           (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e) (fun _ e => by cases e),
         scalarExprModes (opArg_of_expr h)]
       exact printResult check)

/-- The error of an initial value that does not fit is looked at again for
pointers, which reads nothing. -/
theorem initMisfit {s : Check.State} {x : CheckM Unit} {handler : CheckError → CheckM Unit} {Q : Unit → Prop}
    (value : CheckReads x s Q) (fails : ∀ err, CheckReads (handler err) s Q) : CheckReads (tryCatch x handler) s Q :=
  CheckReads.catchAll value fails

/-- An initial value of the fragment whose own check derives it has its
declared target type. -/
theorem checkedInitValueOf {prog : Program} {s : Check.State} {e : Expr} {P : List (Name × Ty)} (target : Ty)
    (h : opExpr prog P e = true) {value : CheckM Ty}
    (check : CheckReads value (booked s ⟨s.slotted, s.slotFrom, standingLiteral e, s.owed⟩) (ScalarTypedAs prog (Strict s) s.vars e)) :
    CheckReads (checkInitValue prog target e value) s (fun _ => ScalarTypedAs prog (Strict s) s.vars e target) := by
  have fits : CheckReads (misfitFirst e .call target fun r => if r then checkExprAs prog true e else value)
      (booked s ⟨s.slotted, s.slotFrom, standingLiteral e, s.owed⟩) (fun _ => ScalarTypedAs prog (Strict s) s.vars e target) :=
    CheckReads.copyLast (resultCopyRetry .call target _ _ (fun _ => typed_fixedIn (.inl rfl)) check)
  unfold checkInitValue
  apply CheckReads.bind (convertLiteral_reads prog _ _ s)
  intro _ _
  have value := standingReads (CheckReads.typedFirst (valueOwn prog e)
    (initMisfit (handler := fun
      | .typeMismatch expected actual => throw (misfitOf e expected actual)
      | err => throw err) fits fun err => by split <;> exact fail _))
  cases e <;> first
    | (simp [opExpr] at h; done)
    | exact CheckReads.bind value fun _ typed =>
        (convertPointerReads (valueTy_plain (typed.valueTy (opExpr_notConstruct h))) _ s).weaken fun _ _ => typed

/-- A successful scalar initializer check derives the expression at its
declared target type. -/
theorem checkedScalarInitValue {prog : Program} {s : Check.State} {e : Expr} {L R : List Name} {P : List (Name × Ty)}
    (target : Ty) (mode : ScalarMode s) (fragment : OpFunctions prog)
    (noTemps : s.vars.any (isTempName ·.name) = false) (locals : LocalVars L R P s.vars)
    (h : opExpr prog P e = true) (avoid : opListUses prog L R e = true) (asRef : Bool := false) :
    CheckReads (checkInitValue prog target e (checkExprAs prog asRef e)) s
      (fun _ => ScalarTypedAs prog (Strict s) s.vars e target) :=
  checkedInitValueOf target h (checkedScalarExpr (s := booked s ⟨s.slotted, s.slotFrom, standingLiteral e, s.owed⟩)
    ⟨mode.phase, mode.quiet⟩ fragment noTemps locals h avoid asRef)

end MojoGrimoire.Soundness
