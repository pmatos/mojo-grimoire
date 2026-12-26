import MojoGrimoireProofs.Soundness.ScalarProgram

/-!
Elaboration when the function owns no slot to destroy, as in a function
of `Int` and `Bool` parameters and locals: no operand contributes a drop,
an operation keeps its syntax, and an assignment has nothing to destroy
before its store. `MojoGrimoire.Soundness.StructElab` uses these for the
expressions of the fragment, and `MojoGrimoire.Soundness.ListElab` for
its statements.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Elab

/-- Without owned slots, an operation destroys nothing before or after it runs. -/
theorem opDrops_no_owned (d : List (List Place × Bool)) (after : List Place) :
    (opDrops [] d after).1 = [] ∧ (opDrops [] d after).2.1 = [] := by
  simp [opDrops, outerOnly]

/-- An operation with no scheduled destruction keeps its elaborated syntax. -/
theorem out_no_drops (ctx : Ctx) (top : Bool) (src e : Expr)
    (u inner moved : List Place) :
    (Elaborated.opAt ctx top src e u [] [] inner moved).out = e := by
  have given : givenLast ctx.prog ctx.sl ctx.env src [] = [] := rfl
  cases top
  · rfl
  · have none : diff [] (locSlots ctx.prog ctx.sl ctx.env src) = [] := rfl
    simp only [Elaborated.opAt, endDrops, given, splitPost, ite_true, List.filter_nil, none]
    split <;> rfl

/-- Assignment with no owned slots has no destruction to schedule before the store. -/
theorem split_no_owned (ctx : Ctx) (owned : ctx.owned = []) (p : Place) (e out : Expr) :
    storeSplit ctx p e out [] = none ∨ storeSplit ctx p e out [] = some [] := by
  suffices h : (storeSplit ctx p e out []).getD [] = [] by
    cases hs : storeSplit ctx p e out [] <;> simp_all
  unfold storeSplit
  simp only [owned, List.contains_nil, Bool.false_eq_true, ite_false, List.filter_nil]
  repeat' split
  all_goals rfl

end MojoGrimoire.Soundness
