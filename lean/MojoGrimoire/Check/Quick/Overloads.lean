import MojoGrimoire.Check.Overloads
import MojoGrimoire.Check.Quick.Functions

/-!
The functions that a call chooses among, found with the tables of the program
(`MojoGrimoire.Core.Index`). Most names have one declaration, and the tables
say so without a look at every function.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- `funCandidates`, which asks the tables of the program first. -/
def quickFunCandidates (prog : Program) (base : Name) : List Candidate :=
  if hasFun prog (overloadName base 1) then candidatesIn prog.funs base else []

@[csimp] theorem funCandidates_eq_quick : funCandidates = quickFunCandidates := by
  funext prog base
  unfold funCandidates quickFunCandidates
  rw [hasFun_eq]
  split <;> simp_all [candidatesIn]

end MojoGrimoire.Check
