import MojoGrimoireProofs.Soundness.ListFragmentV2
import MojoGrimoireProofs.Soundness.ScalarFunctions
import MojoGrimoireProofs.Soundness.SourceFragments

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

/-- The second version of the list-local fragment is sound for every
source program it covers. -/
theorem soundListFunctionsV2 : SoundOnSource ListFunctions.v2 :=
  fun p fragment accepted fuel => runOpFunctions p fragment.ops accepted fuel _

/-- The fragment of functions with list locals is an instance of the
whole-language source soundness statement. -/
theorem soundListFunctions : SoundOnSource ListFunctions :=
  soundListFunctionsV2

end MojoGrimoire.Soundness
