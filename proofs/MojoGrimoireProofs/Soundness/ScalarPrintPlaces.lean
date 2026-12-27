import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Soundness.CallFinish
import MojoGrimoireProofs.Soundness.PrintLeads
import MojoGrimoireProofs.Check.PrintCases
import MojoGrimoire.Check.PrintDrops
import MojoGrimoireProofs.Soundness.StructFragment

/-!
The places that the arguments of `print` keep for a delayed check, and the
marks of those places: only variables, field reads and element reads
contribute them, and checking them again at any marks reads the state alone. No argument of
`print` carries literal storage for a delayed check.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarStmtCheck
open ScalarCheck

/-- Rechecking the places of operands, at any marks, only reads the state. -/
theorem printRecheck (prog : Program) (s : Check.State) (args : List Expr) (ks : List Nat) :
    CheckReads (recheckPlaces prog args ks) s (fun _ => True) := by
  rw [Check.recheckPlaces_eq]
  exact CheckReads.bind (CheckReads.ofReadOnly (Check.CallInput.readonly_mapM _ (fun ⟨e, k⟩ =>
    (Check.lateLocs_readonly prog e).bind fun _ => Check.CallInput.Preserves.pure _) _) s) fun _ _ => recheckLocsReads prog s _

/-- A print argument of the fragment contains no literal storage that
needs a delayed check. -/
theorem printLiterals {P : List (Name × Ty)} (prog : Program) (args : List Expr) (ks : List Nat)
    (fields : ∀ e ∈ args, opArg prog P e = true ∨ ∃ text, e = .str text) :
    recheckLiterals prog args ks = pure () := by
  induction args generalizing ks with
  | nil => exact Check.recheckLiterals_nil prog ks
  | cons a tail ih =>
    cases ks with
    | nil => exact Check.recheckLiterals_cons_nil prog a tail
    | cons k ks =>
      have locs : literalLocs prog a = pure [] := by
        rcases fields a (.head _) with arg | ⟨text, rfl⟩
        · exact scalarLiteralLocs arg
        · exact Check.literalLocs_str prog text
      rw [Check.recheckLiterals_cons prog a tail k ks locs]
      exact ih ks fun b mem => fields b (.tail _ mem)

/-- Neither scalar operands nor literal text leave a getter to clean up. -/
theorem printGettersCleanup {P : List (Name × Ty)} (prog : Program) (args : List Expr)
    (fields : ∀ e ∈ args, opArg prog P e = true ∨ ∃ text, e = .str text) :
    gettersHaveCleanup prog args = false := by
  induction args with
  | nil => exact Check.gettersHaveCleanup_nil prog
  | cons a rest ih =>
    have clean : getterHasCleanup prog a = false := by
      rcases fields a (.head _) with arg | ⟨text, rfl⟩
      · exact scalarGetterCleanup prog arg
      · exact Check.getterHasCleanup_str prog text
    rw [Check.gettersHaveCleanup_cons, clean, ih fun b mem => fields b (.tail _ mem)]
    rfl

/-- An argument of the fragment is no wrapped list literal. -/
theorem notWrapped_of_opArg {prog : Program} {P : List (Name × Ty)} {a : Expr}
    (h : opArg prog P a = true) :
    ∀ t es pre early post, a ≠ .withDrops (.list t es) pre early post := by
  intro t es pre early post he
  subst he
  simp [opArg, opExpr] at h

/-- A scalar print argument has no wrapped literal, so the drops of the
wrapped literals are absent from the scalar fragment's print. -/
theorem printDrops (prog : Program) {P : List (Name × Ty)} (args : List Expr)
    (fields : ∀ e ∈ args, opArg prog P e = true ∨ ∃ text, e = .str text) :
    args.forM (checkPrintLiteralDrops prog) = pure () := by
  induction args with
  | nil => rfl
  | cons a t ih =>
    have ha : checkPrintLiteralDrops prog a = pure () := by
      apply Check.checkPrintLiteralDrops_other
      rcases fields a (.head _) with arg | ⟨text, rfl⟩
      · exact notWrapped_of_opArg arg
      · intro _ _ _ _ _ eq; cases eq
    change checkPrintLiteralDrops prog a >>= (fun _ => t.forM (checkPrintLiteralDrops prog)) = pure ()
    rw [ha, pure_bind]
    exact ih (fun b mem => fields b (.tail _ mem))

/-- A print argument of the fragment is no literal that is built late. -/
theorem printGroups_none {prog : Program} {P : List (Name × Ty)} {args : List Expr}
    (fields : ∀ e ∈ args, opArg prog P e = true ∨ ∃ text, e = .str text) : args.flatMap printGroups = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro a mem
  rcases fields a mem with arg | ⟨text, rfl⟩
  · have forms := opArg_forms arg
    cases a with
    | withDrops inner pre early post => exact absurd rfl (forms.2.2.2.2.1 _ _ _ _)
    | list t es => exact absurd rfl (forms.2.2.1 _ _)
    | _ => rw [printGroups] <;> (intros; contradiction)
  · rw [printGroups] <;> (intros; contradiction)

/-- The check of pointers that reach one place reads the state. -/
theorem pointerAccess_readonly (prog : Program) (es : List Expr) : CallInput.ReadOnly (checkPointerAccess prog es) := by
  have shapeOne (q : Place) : CallInput.ReadOnly (placeShape prog q) := by
    unfold placeShape
    exact CallInput.readonly_try ((Check.CallInput.shape_readonly prog q).bind fun _ => CallInput.Preserves.pure _)
      fun _ => CallInput.Preserves.pure _
  unfold checkPointerAccess
  refine CallInput.Preserves.get.bind fun s => ?_
  dsimp only
  split
  · exact CallInput.Preserves.pure _
  · exact (CallInput.readonly_mapM _ (fun _ => (shapeOne _).bind fun _ => CallInput.Preserves.pure _) _).bind
      fun _ => exclusive_readonly _

/-- Once its arguments are checked, `print` in a program of the fragment
reads the state: its places again, with no literal to build and no getter
that waits. No argument, a number, a `Bool` or a text, holds a pointer that
`print` may change something through. -/
theorem finishTextReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {args : List Expr}
    {strict : Prop} (fields : ∀ e ∈ args, opArg prog P e = true ∨ ∃ text, e = .str text)
    (typed : ∀ e ∈ args, (∃ t, ScalarTypedAs prog strict s.vars e t ∧ (t = .int ∨ t = .bool)) ∨ ∃ text, e = .str text)
    (idle : s.deferred.size ≤ s.slotFrom) (ks : List Nat) : CheckReads (finishText prog false args ks) s (fun _ => True) := by
  have layout : splitLayout args = (none, args) := by
    cases args with
    | nil => rfl
    | cons a rest =>
      rcases fields a (.head _) with arg | ⟨text, rfl⟩
      · have forms := opArg_forms arg
        cases a <;> first | rfl | exact absurd rfl (forms.2.1 _)
      · rfl
  unfold finishText checkLayout finishPrint checkPrintMoves
  rw [layout, printLiterals prog args ks fields, printGroups_none fields, printDrops prog args fields,
    Check.finishGetterLoads_clean prog _ _ (printGettersCleanup prog args fields), printGettersCleanup prog args fields]
  simp only [pure_bind, bind_assoc, List.all_nil, ite_true, Bool.false_eq_true, ite_false]
  apply CheckReads.bind (CheckReads.ofReadOnly (Check.checkViewAccess_readonly prog _) s)
  intro _ _
  apply CheckReads.bind (CheckReads.ofReadOnly (pointerAccess_readonly prog args) s)
  intro _ _
  apply CheckReads.bind (printRecheck prog s args ks)
  intro _ _
  apply CheckReads.bind (CheckReads.rejectOwed s)
  intro _ _
  apply CheckReads.bind (settleStill (fun a mem => ?_) _ idle)
  · intro _ _
    refine CheckReads.bind (claimReads prog idle) fun _ _ => CheckReads.bind (claimReads prog idle) fun _ _ =>
      CheckReads.bindGet fun c => ?_
    apply CheckReads.bind (CheckReads.forIn_unit _ _ fun e mem => ?_)
    rotate_left
    · split
      · next t formed =>
        have leads : reachesNothing t = true := by
          rcases typed e mem with ⟨u, known, scalar⟩ | ⟨text, rfl⟩
          · exact known.leads scalar formed
          · rw [exprTyAt] at formed
            cases formed
            rfl
        rw [Check.reachThrough_plain prog leads, pure_bind]
        exact CheckReads.pure _ trivial
      · exact CheckReads.pure _ trivial
    exact fun _ _ => CheckReads.pure s trivial
  · rcases fields a mem with arg | ⟨text, rfl⟩
    · exact (actualStill (.inl arg)).2
    · exact ⟨by rw [getterOperand] <;> first | rfl | (intros; contradiction), fun _ _ eq => by cases eq⟩

end ScalarStmtCheck
end MojoGrimoire.Soundness
