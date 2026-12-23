import MojoGrimoireProofs.Check.PrintCases
import MojoGrimoireProofs.Check.ElaborationSwapCalls
import MojoGrimoire.Check.Expr
import MojoGrimoireProofs.Check.EnvCases

/-!
The functions of the expression checker's mutual block (`checkExprAs` and
the checks of places, indices, arguments and literals that it calls) are
the same action under the elaborated program as under the source program.
The proof is by strong induction on the measure the block recurses on, a
value's size and the function's level, packed as `5 * size + level`:
`SwapBelow p n` says that each function agrees on every argument whose
measure is below `n`, and each step here proves one function at measure
`n` from `SwapBelow p n`, by unfolding it once (#38).
-/

namespace MojoGrimoire.Check.SwapPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation StoragePreservation

/-- Proves that a call made by a function of the mutual block has a smaller
measure than the call it is made in, from the sizes of the constructors, a
bound of a check of `Below`, or the membership of a list. -/
macro "swap_bound" : tactic => `(tactic| (show _ < _; first
  | (simp only [sizeOf_argChecked_le]; omega)
  | (simp <;> omega)
  | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp at this ⊢ <;> omega)
  | (have := List.sizeOf_lt_of_mem ‹Subtype _›.property; simp at this ⊢ <;> omega)
  | ((try injections); subst_vars; simp <;> omega)
  | (simp at * <;> omega)))

end MojoGrimoire.Check.SwapPreservation
