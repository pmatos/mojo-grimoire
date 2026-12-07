import MojoGrimoire.Soundness.ScalarDeclCheck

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

/-- The places remembered by scalar print arguments, with their marks. -/
theorem printLocs {prog : Program} (fragment : ListFunctions prog) (args : List Expr) (ks : List Nat)
    (free : ∀ e ∈ args, callsFree prog e = true) (scalar : ∀ e ∈ args, scalarExpr e = true) :
    ((args.zip ks).mapM (fun (e,j) => do pure (← lateLocs prog e, j)) : CheckM _) =
      pure ((args.zip ks).map fun (e, j) => (scalarPlaces e, j)) := by
  induction args generalizing ks with
  | nil => rfl
  | cons a tail ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      simp only [List.zip_cons_cons, List.mapM_cons, scalarLateLocs fragment (free a (.head _)) (scalar a (.head _)),
        ih ks (fun b mem => free b (.tail _ mem)) (fun b mem => scalar b (.tail _ mem)), pure_bind,
        List.map_cons]

/-- Rechecking a whole list of scalar places, at any marks, preserves the state. -/
theorem printRecheck {prog : Program} {s : Check.State} (fragment : ListFunctions prog)
    (args : List Expr) (ks : List Nat) (free : ∀ e ∈ args, callsFree prog e = true) (scalar : ∀ e ∈ args, scalarExpr e = true)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access)
    (value : ∀ e ∈ args, CheckReads (checkExprAs prog true e) s (ScalarTypedAs prog (Strict s) s.vars e)) :
    CheckReads (recheckPlaces prog args ks) s (fun _ => True) := by
  simp only [recheckPlaces, printLocs fragment args ks free scalar, pure_bind]
  induction args generalizing ks with
  | nil => exact CheckReads.pure _ trivial
  | cons a tail ih =>
    cases ks with
    | nil => exact CheckReads.pure _ trivial
    | cons k ks =>
      rw [List.zip_cons_cons, List.map_cons]
      unfold recheckLocs
      rw [List.forM]
      apply CheckReads.bind (recheckOne k (scalar a (.head _)) locals (value a (.head _)))
      intro _ _
      exact ih ks (fun b mem => free b (.tail _ mem)) (fun b mem => scalar b (.tail _ mem))
        (fun b mem => value b (.tail _ mem))

/-- A scalar print argument contains no literal storage that needs a delayed check. -/
theorem printLiterals (prog : Program) (args : List Expr) (ks : List Nat)
    (scalar : ∀ e ∈ args, scalarExpr e = true) :
    recheckLiterals prog args ks = pure () := by
  induction args generalizing ks with
  | nil => rfl
  | cons a tail ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      simp [recheckLiterals, scalarLiteralLocs (scalar a (.head _)),
        ih ks (fun b mem => scalar b (.tail _ mem))]

/-- A scalar print argument has no wrapped literal, so the drops of the
wrapped literals are absent from the scalar fragment's print. -/
theorem printDrops (prog : Program) (args : List Expr)
    (scalar : ∀ e ∈ args, scalarExpr e = true) :
    args.forM (checkPrintLiteralDrops prog) = pure () := by
  induction args with
  | nil => rfl
  | cons a t ih =>
    have ha : checkPrintLiteralDrops prog a = pure () := by
      cases a <;> simp_all [scalarExpr, checkPrintLiteralDrops]
    change checkPrintLiteralDrops prog a >>= (fun _ => t.forM (checkPrintLiteralDrops prog)) = pure ()
    rw [ha, pure_bind]
    exact ih (fun b mem => scalar b (.tail _ mem))

end ScalarStmtCheck
open ScalarStmtCheck

/-- Success of the full print checker yields one derivation per argument,
even in the presence of prechecks and postchecks for diagnostic order. -/
theorem checkedScalarPrint {prog : Program} {sig : FunDecl} {s : Check.State} {args : List Expr}
    {L : List Name} (mode : ScalarMode s) (fragment : ListFunctions prog)
    (ordinary : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L s.vars)
    (free : ∀ e ∈ args, callsFree prog e = true) (scalar : ∀ e ∈ args, scalarExpr e = true) (avoid : ∀ e ∈ args, avoids prog L e = true) :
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
      CheckReads (action e) s (fun _ => q e) := by
    apply CheckReads.bind (checkedScalarPrintArg mode fragment ordinary locals
      (free e.val e.property) (scalar e.val e.property) (avoid e.val e.property))
    intro _ typed
    exact (markReads s).weaken (fun _ _ => typed)
  have preparation := mapMarks args.attach action s q each
  apply CheckReads.bind (CheckReads.typedFirst _ preparation)
  intro marks typed
  apply CheckReads.bind (printRecheck fragment args marks free scalar (fun v mem => (locals v mem).1)
    fun e mem => checkedScalarExpr mode fragment ordinary locals (free e mem) (scalar e mem) (avoid e mem) true)
  intro _ _
  rw [printLiterals prog args _ scalar]
  have noCleanup := ScalarCheck.scalarGettersCleanup prog
    ((scalarArgs_eq_all args).trans (List.all_eq_true.mpr scalar))
  simp only [finishGetterLoads, noCleanup, Bool.false_eq_true, ite_false, pure_bind]
  rw [printDrops prog args scalar]
  exact CheckReads.pure s (fun e mem => typed ⟨e, mem⟩ (List.mem_attach ..))

end MojoGrimoire.Soundness
