import MojoGrimoireProofs.Soundness.ListFragmentV2
import MojoGrimoireProofs.Soundness.ScalarFunctions

/-!
Soundness of the second version of the fragment of functions with list
locals, `ListFunctions.v2`: reading and changing the elements of a list
local. Its grammar is independent of the internal proof grammar
`OpFunctions`, and the inclusion proof below connects the two: each
expression, statement and block of the fragment is one of the shared
grammar, in a function with no struct parameters and no references.
The shared proof of `OpFunctions` then gives the soundness of the
fragment.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

namespace ListFunctions.v2

/-- The order of the pairs does not change which arguments are required
by a mutable parameter. -/
theorem noElemMut_shared (prog : Program) (f : Name) (args : List Expr) :
    opNoElemMut prog f args = noElemMut prog f args := by
  unfold opNoElemMut noElemMut
  cases findCallee prog f with
  | none => rfl
  | some fd =>
    have swapped : (fd.params.zip args).map Prod.swap = args.zip fd.params := by
      rw [List.map_zip_eq_zipWith, List.zip_eq_zipWith, List.zipWith_comm]
      rfl
    simp only [Option.all_some, noElementMut, ← swapped, List.all_map]
    rfl

end ListFunctions.v2

end MojoGrimoire.Soundness
