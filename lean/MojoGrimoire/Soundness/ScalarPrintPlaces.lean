import MojoGrimoire.Soundness.ScalarArgCheck

/-!
The places that the arguments of `print` keep for a delayed check, and the
marks of those places: only variables and field reads contribute them, and
checking them again at any marks reads the state alone. No argument of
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

end ScalarStmtCheck
end MojoGrimoire.Soundness
