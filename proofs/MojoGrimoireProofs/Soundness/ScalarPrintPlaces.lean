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

/-- An argument of the fragment is no wrapped list literal. -/
theorem notWrapped_of_opArg {prog : Program} {P : List (Name × Ty)} {a : Expr}
    (h : opArg prog P a = true) :
    ∀ t es pre early post, a ≠ .withDrops (.list t es) pre early post := by
  intro t es pre early post he
  subst he
  simp [opArg, opExpr] at h

end ScalarStmtCheck
end MojoGrimoire.Soundness
