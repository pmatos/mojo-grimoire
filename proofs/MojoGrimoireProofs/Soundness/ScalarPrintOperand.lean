import MojoGrimoireProofs.Soundness.CheckerReads
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Soundness.StructCallCheck
import MojoGrimoireProofs.Soundness.StructElab
import MojoGrimoireProofs.Check.PrintCases
import MojoGrimoireProofs.Soundness.ScalarPrintPlaces

/-!
Validating `print` used as a value, in a program of the fragment: each of
its arguments is checked and marked, and its places and literals rechecked,
which reads the state; success types each argument at a printable scalar and
the call at `None`. The types it builds for the arguments are as many as the
arguments, and each is an `Int` or a `Bool`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- The types that a check of `print` arguments gave each of them, when
each check gives one and a printable type. -/
noncomputable def printTypes {prog : Program} {strict : Prop} {vars : List VarState} :
    (args : List Expr) → (∀ a, a ∈ args → ∃ t, ScalarTypedAs prog strict vars a t ∧
      (t = .int ∨ t = .bool)) → List Ty
  | [], _ => []
  | a :: rest, typed =>
    (typed a (.head _)).choose :: printTypes rest fun b mem => typed b (.tail _ mem)

/-- The types of `printTypes` are as many as the arguments. -/
theorem printTypes_length {prog : Program} {strict : Prop} {vars : List VarState} (args : List Expr)
    (typed : ∀ a, a ∈ args → ∃ t, ScalarTypedAs prog strict vars a t ∧ (t = .int ∨ t = .bool)) :
    (printTypes args typed).length = args.length := by
  induction args with
  | nil => rw [printTypes.eq_def]; dsimp only; rfl
  | cons a rest ih => rw [printTypes.eq_def]; dsimp only; simp [ih]

/-- Each argument is typed at the type that `printTypes` puts beside it. -/
theorem printTypes_typed {prog : Program} {strict : Prop} {vars : List VarState} (args : List Expr)
    (typed : ∀ a, a ∈ args → ∃ t, ScalarTypedAs prog strict vars a t ∧ (t = .int ∨ t = .bool)) :
    ∀ a t, (a, t) ∈ args.zip (printTypes args typed) → ScalarTypedAs prog strict vars a t := by
  induction args with
  | nil => intro a t mem; rw [printTypes.eq_def] at mem; dsimp only at mem; cases mem
  | cons a rest ih =>
    intro x t mem
    rw [printTypes.eq_def] at mem; dsimp only at mem
    simp only [List.zip_cons_cons, List.mem_cons] at mem
    rcases mem with ⟨rfl, rfl⟩ | mem
    · exact ((typed a (.head _)).choose_spec).1
    · exact ih (fun b mem => typed b (.tail _ mem)) x t mem

/-- The type `printTypes` puts beside each argument of the fragment is an
`Int` or a `Bool`. -/
theorem printTypes_scalar {prog : Program} {strict : Prop} {vars : List VarState} (args : List Expr)
    (typed : ∀ a, a ∈ args → ∃ t, ScalarTypedAs prog strict vars a t ∧ (t = .int ∨ t = .bool)) :
    ∀ t ∈ printTypes args typed, t = .int ∨ t = .bool := by
  induction args with
  | nil => intro t mem; rw [printTypes.eq_def] at mem; dsimp only at mem; cases mem
  | cons a rest ih =>
    intro t mem
    rw [printTypes.eq_def] at mem; dsimp only at mem
    simp only [List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ((typed a (.head _)).choose_spec).2
    · exact ih (fun b mem => typed b (.tail _ mem)) t mem

end MojoGrimoire.Soundness
