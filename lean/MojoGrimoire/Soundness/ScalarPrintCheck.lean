import MojoGrimoire.Soundness.ScalarDeclCheck
import MojoGrimoire.Check.PrintCases
import MojoGrimoire.Soundness.ScalarPrintPlaces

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
  rw [Check.checkSimple_print]
  apply CheckReads.bind (rejectCalledVar_reads prog s "print" (typeArgs prog args))
  intro _ _
  let action (e : {e // e ∈ args}) : CheckM Nat := do checkPrintArg prog e.val; mark
  let q := fun e : {e // e ∈ args} =>
    (∃ t, ScalarTypedAs prog (Strict s) s.vars e.val t ∧ (t = .int ∨ t = .bool)) ∨ ∃ text, e.val = .str text
  have each (e : {e // e ∈ args}) (_ : e ∈ args.attach) :
      CheckReads (action e) s (fun _ => q e) := by
    have arg : CheckReads (checkPrintArg prog e.val) s (fun _ => q e) := by
      rcases opPrintExpr_iff.mp (exprs e.val e.property) with scalar | ⟨text, eq⟩
      · exact (checkedScalarPrintArg mode fragment ordinary locals scalar
          (avoid e.val e.property)).weaken fun _ typed => .inl typed
      · rw [eq, Check.checkPrintArg_str]
        exact CheckReads.pure _ (.inr ⟨text, eq⟩)
    exact CheckReads.bind arg fun _ typed => (markReads s).weaken fun _ _ => typed
  have preparation := mapMarks args.attach action s q each
  apply CheckReads.bind (preparation.agrees (deferMatch?_agrees _ _ _))
  intro marks typed
  have fields : ∀ e ∈ args, opArg prog P e = true ∨ ∃ text, e = .str text :=
    fun e mem => (opPrintExpr_iff.mp (exprs e mem)).imp_left opArg_of_expr
  apply CheckReads.bind (printRecheck fragment args marks fields)
  intro _ _
  rw [printLiterals prog args marks fields, printMoves prog args fields,
    Check.finishGetterLoads_clean prog _ _ (printGettersCleanup prog args fields),
    printDrops prog args fields]
  simp only [pure_bind]
  exact CheckReads.pure s (fun e mem => typed ⟨e, mem⟩ (List.mem_attach ..))

end MojoGrimoire.Soundness
