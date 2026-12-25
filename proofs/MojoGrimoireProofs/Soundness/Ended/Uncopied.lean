import MojoGrimoireProofs.Soundness.Ended.Lending

/-!
No argument that the check of a program's ends accepts is a value that
`T(copy=x)` makes, with its ends or without them: a new struct and a method
of a list take each of them as it is (`MojoGrimoire.Soundness.Uncopied`).
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {q : Program} {h h' : Held}

/-- What holds of the arguments `args` with their ends and without them. -/
def Taken (args : List Expr) : Prop := (∀ a ∈ args, Uncopied a) ∧ ∀ a ∈ stripExprs args, Uncopied a

theorem Taken.cons {a : Expr} {args : List Expr} (first : Unmoved a ∧ Unmoved (stripExpr a)) (rest : Taken args) : Taken (a :: args) := by
  constructor
  · intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first.1.2
    · exact rest.1 b mem
  · intro b mem
    rw [stripExprs] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first.2.2
    · exact rest.2 b mem

theorem Taken.nil : Taken [] := ⟨nofun, by rw [stripExprs]; exact nofun⟩

/-- The operands of a list method. -/
theorem written_taken {args : List Expr} : ∀ {h h' : Held} {ls : List (Option Late)}, written q h args = some (h', ls) → Taken args := by
  induction args with
  | nil => intro _ _ _ _; exact .nil
  | cons a args ih =>
    intro h h' ls k
    rw [written] at k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨⟨h₁, l⟩, k₁, ⟨h₂, ls'⟩, k₂, -⟩ := k
    exact .cons (operand_still k₁) (ih k₂)

/-- The operands of the fields of a new struct. -/
theorem fields_taken {args : List Expr} : ∀ {fs : List (Name × Ty)} {h h' : Held} {ls : List (Option Late)},
    fields q h fs args = some (h', ls) → Taken args := by
  induction args with
  | nil => intro _ _ _ _ _; exact .nil
  | cons a args ih =>
    intro fs h h' ls k
    cases fs with
    | nil => rw [fields.eq_def] at k; cases k
    | cons f fs =>
      obtain ⟨x, t⟩ := f
      rw [fields.eq_def] at k
      cases t
      case struct s =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
        obtain ⟨h₁, k₁, ⟨h₂, ls'⟩, k₂, -⟩ := k
        exact .cons (made_still k₁) (ih k₂)
      all_goals
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
        obtain ⟨⟨h₁, l⟩, k₁, ⟨h₂, ls'⟩, k₂, -⟩ := k
        exact .cons (operand_still k₁) (ih k₂)

end MojoGrimoire.Soundness.Ended
