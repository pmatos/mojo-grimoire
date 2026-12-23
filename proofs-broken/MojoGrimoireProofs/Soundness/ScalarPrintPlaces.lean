import MojoGrimoireProofs.Soundness.ScalarArgCheck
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

/-- The places remembered by print arguments of the fragment, with their
marks. -/
theorem printLocs {prog : Program} {P : List (Name × Ty)} (fragment : OpFunctions prog) (args : List Expr)
    (ks : List Nat) (fields : ∀ e ∈ args, opArg prog P e = true ∨ ∃ text, e = .str text) :
    ((args.zip ks).mapM (fun (e,j) => do pure (← lateLocs prog e, j)) : CheckM _) =
      pure ((args.zip ks).map fun (e, j) => (scalarPlaces e, j)) := by
  induction args generalizing ks with
  | nil => rfl
  | cons a tail ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      have locs : lateLocs prog a = pure (scalarPlaces a) := by
        rcases fields a (.head _) with arg | ⟨text, rfl⟩
        · exact scalarLateLocs fragment arg
        · exact Check.lateLocs_str prog text
      simp only [List.zip_cons_cons, List.mapM_cons, locs,
        ih ks (fun b mem => fields b (.tail _ mem)), pure_bind, List.map_cons]

/-- Rechecking the places of print arguments of the fragment, at any
marks, only reads the state. -/
theorem printRecheck {prog : Program} {P : List (Name × Ty)} {s : Check.State} (fragment : OpFunctions prog)
    (args : List Expr) (ks : List Nat) (fields : ∀ e ∈ args, opArg prog P e = true ∨ ∃ text, e = .str text) :
    CheckReads (recheckPlaces prog args ks) s (fun _ => True) := by
  simp only [Check.recheckPlaces_eq, printLocs fragment args ks fields, pure_bind]
  exact recheckLocsReads prog s _

end ScalarStmtCheck
end MojoGrimoire.Soundness
