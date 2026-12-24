import MojoGrimoireProofs.Soundness.ScalarDeclCheck
import MojoGrimoireProofs.Check.PrintCases
import MojoGrimoireProofs.Check.OperandTypes
import MojoGrimoireProofs.Soundness.ScalarPrintPlaces
import MojoGrimoireProofs.Soundness.ScalarPrintOperand

/-!
The checker prepares print arguments, remembers their change marks and
rechecks their delayed loads. A string literal contributes only its
text and has no delayed load. In the scalar fragment an argument changes
the checker state only in the changes it records, which invalidate no
whole variable, so the recheck succeeds whatever the marks are.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck

namespace ScalarStmtCheck

/-- A check that rejects a local hiding a builtin can fail on its earlier
diagnostic. Success changes nothing but the changes recorded. -/
theorem rejectCalledVar_reads (prog : Program) (s : Check.State) (f : Name) (typing : CheckM Unit) :
    CheckReads (rejectCalledVar prog f typing) s (fun _ => True) := by
  unfold rejectCalledVar findVar
  apply CheckReads.bind (P := fun _ => True)
  · apply CheckReads.bind (CheckReads.get s)
    intro _ _
    exact CheckReads.pure _ trivial
  · intro _ _
    exact CheckReads.rejectMisfit _ _ _

/-- A sequence of successful element checks preserves the frame and gives
each element its own typing fact. -/
theorem mapMarks {α : Type} (xs : List α) (f : α → CheckM Nat) (s : Check.State)
    (q : α → Prop) (each : ∀ a ∈ xs, CheckReads (f a) s (fun _ => q a)) :
    CheckReads (xs.mapM f) s (fun _ => ∀ a ∈ xs, q a) := by
  induction xs with
  | nil => exact CheckReads.pure _ (by simp)
  | cons a rest ih =>
    rw [List.mapM_cons]
    apply CheckReads.bind (each a (.head _))
    intro _ qa
    apply CheckReads.bind (ih fun b mem => each b (.tail _ mem))
    intro _ qs
    exact CheckReads.pure _ fun b mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ qa) (qs b)

end ScalarStmtCheck
open ScalarStmtCheck

/-- Each argument of a successfully checked print statement is a typed
scalar or literal text, even with prechecks and postchecks for diagnostic order. -/
theorem checkedScalarPrint {prog : Program} {sig : FunDecl} {s : Check.State} {args : List Expr}
    {L R : List Name} {P : List (Name × Ty)} (mode : ScalarMode s) (fragment : OpFunctions prog)
    (ordinary : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L R P s.vars)
    (exprs : ∀ e ∈ args, opPrintExpr prog P e = true) (avoid : ∀ e ∈ args, opListUses prog L R e = true) :
    CheckReads (checkSimple prog sig (.print args)) s
      (fun _ => ∀ e ∈ args, (∃ t, ScalarTypedAs prog (Strict s) s.vars e t ∧ (t = .int ∨ t = .bool)) ∨
        ∃ text, e = .str text) := by
  have noLayout : (splitLayout args).1 = none := by
    cases args with
    | nil => rfl
    | cons e rest => cases e <;> first | rfl | (have shown := exprs _ (.head _); simp [opPrintExpr, opExpr] at shown)
  rw [Check.checkSimple_print_plain prog sig noLayout]
  apply CheckReads.bind (rejectCalledVar_reads prog s "print" (typeArgs prog args))
  intro _ _
  let act (e : {e // e ∈ args}) : CheckM Nat := do checkPrintArg prog e.val; mark
  let q := fun e : {e // e ∈ args} =>
    (∃ t, ScalarTypedAs prog (Strict s) s.vars e.val t ∧ (t = .int ∨ t = .bool)) ∨ ∃ text, e.val = .str text
  let k : Booking := ⟨true, s.deferred.size, s.standing⟩
  have each (e : {e // e ∈ args}) (_ : e ∈ args.attach) : CheckReads (act e) (booked s k) (fun _ => q e) := by
    have arg : CheckReads (checkPrintArg prog e.val) (booked s k) (fun _ => q e) := by
      rcases opPrintExpr_iff.mp (exprs e.val e.property) with scalar | ⟨text, eq⟩
      · exact (checkedScalarPrintArg (s := booked s k) ⟨mode.phase, mode.quiet⟩ fragment ordinary locals scalar
          (avoid e.val e.property)).weaken fun _ typed => .inl typed
      · rw [eq, Check.checkPrintArg_str]
        exact CheckReads.pure _ (.inr ⟨text, eq⟩)
    exact CheckReads.bind arg fun _ typed => (markReads _).weaken fun _ _ => typed
  have fields : ∀ e ∈ args, opArg prog P e = true ∨ ∃ text, e = .str text :=
    fun e mem => (opPrintExpr_iff.mp (exprs e mem)).imp_left opArg_of_expr
  apply CheckReads.bind (P := fun _ => ∀ e (mem : e ∈ args), q ⟨e, mem⟩)
  · refine CheckReads.operation (P := fun _ => ∀ e ∈ args.attach, q e) ?_ fun ks typed => ?_
    · rw [seqLeft_eq_bind]
      refine CheckReads.bind (CheckReads.deferMatch? _ _ (mapMarks args.attach act (booked s k) q each)) fun _ typed => ?_
      exact CheckReads.bind (CheckReads.ofReadOnly (Check.checkViewAccess_readonly prog args) _)
        fun _ _ => CheckReads.pure _ typed
    · exact (finishTextReads (s := {s with slotFrom := s.deferred.size}) fields (Nat.le_refl _) ks).weaken
        fun _ _ e mem => typed ⟨e, mem⟩ (List.mem_attach ..)
  · intro _ typed
    rw [bind_pure_unit]
    apply CheckReads.bind (P := fun _ => True) (CheckReads.bind (instRecordReads mode.phase _) fun _ _ =>
      instRecordReads mode.phase _)
    intro _ _
    refine (CheckReads.forIn_unit args _ fun a _ => ?_).weaken fun _ _ => typed
    have type := Check.operandTy_readonly prog a
    have ends : ∀ t, Check.CallInput.ReadOnly (requireDeinitable prog t "(expression temporary)") := fun t => by
      unfold requireDeinitable
      split
      · exact Check.TypeCleanup.throw_readonly _ _
      · exact Check.CallInput.Preserves.pure _
    refine CheckReads.ofReadOnly ?_ s
    split
    · refine type.bind fun t => ?_
      split
      · exact (ends _).bind fun _ => Check.CallInput.Preserves.pure _
      · exact Check.CallInput.Preserves.pure _
    · exact Check.CallInput.Preserves.pure _

end MojoGrimoire.Soundness
