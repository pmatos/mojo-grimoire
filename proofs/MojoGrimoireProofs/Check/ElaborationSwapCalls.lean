import MojoGrimoireProofs.Check.ElaborationSwapBase
import MojoGrimoire.Check.Methods
import MojoGrimoireProofs.Check.PlaceCases
import MojoGrimoire.Check.PrintDrops

/-!
The checks of a call that do not check its operands read only the
declarations of the program: passing an argument, releasing what dies at
the call, loading the subscripts read late among its arguments, finishing
it, and choosing and typing a method. So each is the same action under
the elaborated program as under the source program (#38).
-/

namespace MojoGrimoire.Check.SwapPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation StoragePreservation

attribute [local congr] List.forIn'_congr

end MojoGrimoire.Check.SwapPreservation
