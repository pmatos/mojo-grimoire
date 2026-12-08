import MojoGrimoire.Soundness.ScalarDeclCheck
import MojoGrimoire.Check.PrintCases

/-!
The checker prepares print arguments, remembers their change marks and
rechecks their delayed loads. In the scalar fragment an argument changes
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

/-- The places remembered by print arguments of the fragment, with their
marks. -/
theorem printLocs {prog : Program} {P : List (Name × Ty)} (fragment : OpFunctions prog) (args : List Expr)
    (ks : List Nat) (fields : ∀ e ∈ args, opArg prog P e = true) :
    ((args.zip ks).mapM (fun (e,j) => do pure (← lateLocs prog e, j)) : CheckM _) =
      pure ((args.zip ks).map fun (e, j) => (scalarPlaces e, j)) := by
  induction args generalizing ks with
  | nil => rfl
  | cons a tail ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      simp only [List.zip_cons_cons, List.mapM_cons, scalarLateLocs fragment (fields a (.head _)),
        ih ks (fun b mem => fields b (.tail _ mem)), pure_bind, List.map_cons]

/-- Rechecking the places of print arguments of the fragment, at any
marks, only reads the state. -/
theorem printRecheck {prog : Program} {P : List (Name × Ty)} {s : Check.State} (fragment : OpFunctions prog)
    (args : List Expr) (ks : List Nat) (fields : ∀ e ∈ args, opArg prog P e = true) :
    CheckReads (recheckPlaces prog args ks) s (fun _ => True) := by
  simp only [Check.recheckPlaces_eq, printLocs fragment args ks fields, pure_bind]
  exact recheckLocsReads prog s _

/-- A print argument of the fragment contains no literal storage that
needs a delayed check. -/
theorem printLiterals {P : List (Name × Ty)} (prog : Program) (args : List Expr) (ks : List Nat)
    (fields : ∀ e ∈ args, opArg prog P e = true) :
    recheckLiterals prog args ks = pure () := by
  induction args generalizing ks with
  | nil => rfl
  | cons a tail ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      simp [recheckLiterals, scalarLiteralLocs (fields a (.head _)),
        ih ks (fun b mem => fields b (.tail _ mem))]

/-- A scalar print argument has no wrapped literal, so the drops of the
wrapped literals are absent from the scalar fragment's print. -/
theorem printDrops (prog : Program) (P : List (Name × Ty)) (args : List Expr)
    (exprs : ∀ e ∈ args, opExpr prog P e = true) :
    args.forM (checkPrintLiteralDrops prog) = pure () := by
  induction args with
  | nil => rfl
  | cons a t ih =>
    have ha : checkPrintLiteralDrops prog a = pure () := by
      apply Check.checkPrintLiteralDrops_other
      intro t es pre early post heq
      have := exprs a (.head _)
      rw [heq] at this
      simp [opExpr] at this
    change checkPrintLiteralDrops prog a >>= (fun _ => t.forM (checkPrintLiteralDrops prog)) = pure ()
    rw [ha, pure_bind]
    exact ih (fun b mem => exprs b (.tail _ mem))

end ScalarStmtCheck
open ScalarStmtCheck

/-- Success of the full print checker yields one derivation per argument,
even in the presence of prechecks and postchecks for diagnostic order. -/
theorem checkedScalarPrint {prog : Program} {sig : FunDecl} {s : Check.State} {args : List Expr}
    {L : List Name} {P : List (Name × Ty)} (mode : ScalarMode s) (fragment : OpFunctions prog)
    (ordinary : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L P s.vars)
    (exprs : ∀ e ∈ args, opExpr prog P e = true) (avoid : ∀ e ∈ args, avoids prog L e = true) :
    CheckReads (checkSimple prog sig (.print args)) s
      (fun _ => ∀ e ∈ args, ∃ t, ScalarTypedAs prog (Strict s) s.vars e t ∧ (t = .int ∨ t = .bool)) := by
  rw [Check.checkSimple_print]
  apply CheckReads.bind (rejectCalledVar_reads prog s "print" (typeArgs prog args))
  intro _ _
  let action (e : {e // e ∈ args}) : CheckM Nat := do checkPrintArg prog e.val; mark
  let q := fun e : {e // e ∈ args} =>
    ∃ t, ScalarTypedAs prog (Strict s) s.vars e.val t ∧ (t = .int ∨ t = .bool)
  have each (e : {e // e ∈ args}) (_ : e ∈ args.attach) :
      CheckReads (action e) s (fun _ => q e) := by
    apply CheckReads.bind (checkedScalarPrintArg mode fragment ordinary locals
      (exprs e.val e.property) (avoid e.val e.property))
    intro _ typed
    exact (markReads s).weaken (fun _ _ => typed)
  have preparation := mapMarks args.attach action s q each
  apply CheckReads.bind (CheckReads.typedFirst _ preparation)
  intro marks typed
  have fields : ∀ e ∈ args, opArg prog P e = true := fun e mem => opArg_of_expr (exprs e mem)
  apply CheckReads.bind (printRecheck fragment args marks fields)
  intro _ _
  rw [printLiterals prog args _ fields]
  have noCleanup := ScalarCheck.scalarGettersCleanup prog
    ((opArgs_eq_all prog P args).trans (List.all_eq_true.mpr fields))
  simp only [finishGetterLoads, noCleanup, Bool.false_eq_true, ite_false, pure_bind]
  rw [printDrops prog P args exprs]
  exact CheckReads.pure s (fun e mem => typed ⟨e, mem⟩ (List.mem_attach ..))

end MojoGrimoire.Soundness
