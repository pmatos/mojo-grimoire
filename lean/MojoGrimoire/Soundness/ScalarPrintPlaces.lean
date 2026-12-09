import MojoGrimoire.Soundness.ScalarArgCheck
import MojoGrimoire.Check.PrintCases
import MojoGrimoire.Check.PrintDrops
import MojoGrimoire.Soundness.StructFragment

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

/-- An argument of the fragment is no wrapped list literal. -/
theorem notWrapped_of_opArg {prog : Program} {P : List (Name × Ty)} {a : Expr}
    (h : opArg prog P a = true) :
    ∀ t es pre early post, a ≠ .withDrops (.list t es) pre early post := by
  intro t es pre early post he
  subst he
  simp [opArg, opExpr] at h

/-- A scalar print argument has no wrapped literal, so the drops of the
wrapped literals are absent from the scalar fragment's print. -/
theorem printDrops (prog : Program) (_P : List (Name × Ty)) (args : List Expr)
    (notWrapped : ∀ e ∈ args, ∀ t es pre early post,
      e ≠ .withDrops (.list t es) pre early post) :
    args.forM (checkPrintLiteralDrops prog) = pure () := by
  induction args with
  | nil => rfl
  | cons a t ih =>
    have ha : checkPrintLiteralDrops prog a = pure () := by
      apply Check.checkPrintLiteralDrops_other
      exact notWrapped a (.head _)
    change checkPrintLiteralDrops prog a >>= (fun _ => t.forM (checkPrintLiteralDrops prog)) = pure ()
    rw [ha, pure_bind]
    exact ih (fun b mem => notWrapped b (.tail _ mem))

end ScalarStmtCheck
end MojoGrimoire.Soundness
