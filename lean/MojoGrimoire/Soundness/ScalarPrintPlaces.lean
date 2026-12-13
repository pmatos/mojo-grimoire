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

/-- Scalars and literal text transfer no elements when printed. -/
theorem printMoves {P : List (Name × Ty)} (prog : Program) (args : List Expr)
    (fields : ∀ e ∈ args, opArg prog P e = true ∨ ∃ text, e = .str text) :
    checkPrintMoves prog args = pure () := by
  have none : args.flatMap printGroups = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun e mem => ?_
    rcases fields e mem with h | ⟨_, rfl⟩
    · rcases opArg_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ |
        ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> simp [printGroups]
    · simp [printGroups]
  simp [checkPrintMoves, none]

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

end ScalarStmtCheck
end MojoGrimoire.Soundness
