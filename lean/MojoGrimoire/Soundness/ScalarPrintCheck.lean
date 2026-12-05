import MojoGrimoire.Soundness.ScalarDeclCheck

/-!
The checker prepares print arguments, remembers their change marks and
rechecks their delayed loads. In the scalar fragment all the arguments
preserve the checker state, so every mark denotes the same position.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck

namespace ScalarStmtCheck

/-- A check that rejects a local hiding a builtin can fail on its earlier
diagnostic. Success leaves the original state unchanged. -/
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
each element its own typing fact and the common change mark. -/
theorem mapMarks {α : Type} (xs : List α) (f : α → CheckM Nat) (s : Check.State)
    (k : Nat) (q : α → Prop) (each : ∀ a ∈ xs, CheckReads (f a) s (fun n => n = k ∧ q a)) :
    CheckReads (xs.mapM f) s (fun marks => marks = List.replicate xs.length k ∧ ∀ a ∈ xs, q a) := by
  induction xs with
  | nil => exact CheckReads.pure _ (by simp)
  | cons a rest ih =>
    rw [List.mapM_cons]
    apply CheckReads.bind (each a (.head _))
    rintro _ ⟨rfl, qa⟩
    apply CheckReads.bind (ih fun b mem => each b (.tail _ mem))
    rintro _ ⟨rfl, qs⟩
    exact CheckReads.pure _ ⟨rfl, fun b mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ qa) (qs b)⟩

/-- The places remembered by a scalar print argument and its unchanged mark. -/
theorem printLocs {prog : Program} (fragment : ScalarFunctions prog) (args : List Expr) (k : Nat)
    (scalar : ∀ e ∈ args, scalarExpr e = true) :
    ((args.zip (List.replicate args.length k)).mapM
      (fun (e,j) => do pure (← lateLocs prog e, j)) : CheckM _) =
      pure (args.map (fun e => (scalarPlaces e, k))) := by
  induction args with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.mapM_cons,
      scalarLateLocs fragment (scalar a (.head _)), ih (fun b mem => scalar b (.tail _ mem)), pure_bind,
      List.map_cons]

/-- Rechecking a whole list of scalar places at their marks preserves the state. -/
theorem printRecheck {prog : Program} {s : Check.State} (fragment : ScalarFunctions prog)
    (args : List Expr) (scalar : ∀ e ∈ args, scalarExpr e = true)
    (value : ∀ e ∈ args, CheckReads (checkExprAs prog true e) s (ScalarTypedAs prog (Strict s) s.vars e)) :
    CheckReads (recheckPlaces prog args (List.replicate args.length s.changes.length)) s (fun _ => True) := by
  simp only [recheckPlaces, printLocs fragment args _ scalar, pure_bind]
  induction args with
  | nil => exact CheckReads.pure _ trivial
  | cons a tail ih =>
    rw [List.map_cons]
    unfold recheckLocs
    rw [List.forM]
    apply CheckReads.bind (recheckOne (scalar a (.head _)) (value a (.head _)))
    intro _ _
    exact ih (fun b mem => scalar b (.tail _ mem)) (fun b mem => value b (.tail _ mem))

/-- A scalar print argument contains no literal storage that needs a delayed check. -/
theorem printLiterals (prog : Program) (args : List Expr) (k : Nat)
    (scalar : ∀ e ∈ args, scalarExpr e = true) :
    recheckLiterals prog args (List.replicate args.length k) = pure () := by
  induction args with
  | nil => rfl
  | cons a tail ih =>
    simp [List.replicate_succ, recheckLiterals, scalarLiteralLocs (scalar a (.head _)),
      ih (fun b mem => scalar b (.tail _ mem))]

end ScalarStmtCheck
open ScalarStmtCheck

/-- Success of the full print checker yields one derivation per argument,
even in the presence of prechecks and postchecks for diagnostic order. -/
theorem checkedScalarPrint {prog : Program} {sig : FunDecl} {s : Check.State} {args : List Expr}
    (mode : ScalarMode s) (fragment : ScalarFunctions prog)
    (ordinary : s.vars.any (isTempName ·.name) = false)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access ∧ (v.ty = .int ∨ v.ty = .bool))
    (scalar : ∀ e ∈ args, scalarExpr e = true) :
    CheckReads (checkSimple prog sig (.print args)) s
      (fun _ => ∀ e ∈ args, ∃ t, ScalarTypedAs prog (Strict s) s.vars e t ∧ (t = .int ∨ t = .bool)) := by
  unfold checkSimple
  dsimp only
  apply CheckReads.bind (rejectCalledVar_reads prog s "print" (typeArgs prog args))
  intro _ _
  let action (e : {e // e ∈ args}) : CheckM Nat := do checkPrintArg prog e.val; mark
  let q := fun e : {e // e ∈ args} =>
    ∃ t, ScalarTypedAs prog (Strict s) s.vars e.val t ∧ (t = .int ∨ t = .bool)
  have each (e : {e // e ∈ args}) (_ : e ∈ args.attach) :
      CheckReads (action e) s (fun n => n = s.changes.length ∧ q e) := by
    apply CheckReads.bind (checkedScalarPrintArg mode fragment ordinary locals (scalar e.val e.property))
    intro _ typed
    exact (markReads s).weaken (fun _ eq => ⟨eq, typed⟩)
  have preparation := mapMarks args.attach action s s.changes.length q each
  apply CheckReads.bind (CheckReads.typedFirst _ preparation)
  rintro marks ⟨same, typed⟩
  simp only [List.length_attach] at same
  subst marks
  apply CheckReads.bind (printRecheck fragment args scalar fun e mem =>
    checkedScalarExpr mode fragment ordinary locals (scalar e mem) true)
  intro _ _
  rw [printLiterals prog args _ scalar]
  have noCleanup := ScalarCheck.scalarGettersCleanup prog
    ((scalarArgs_eq_all args).trans (List.all_eq_true.mpr scalar))
  simp only [finishGetterLoads, noCleanup, Bool.false_eq_true, ite_false, pure_bind]
  exact CheckReads.pure s (fun e mem => typed ⟨e, mem⟩ (List.mem_attach ..))

end MojoGrimoire.Soundness
