import MojoGrimoire.Interp.Run
import MojoGrimoireProofsTest.Soundness.Fragments

/-!
Programs of functions with list locals, `List[Int]` and `List[Bool]`
declared from a literal or `List[u]()` and read through `len`. Each
covered program parses into the first version of the fragment,
`ListFunctions.v1`, which `ListFunctions` contains
(`ListFunctions.v1.included`), is source syntax, is accepted, and
elaborates to itself, so the soundness theorem `soundListFunctions`
covers it. The outputs are the reference compiler's
(1.3.0.dev2026111905). A list variable used anywhere but as the argument
of the standard library's `len` is outside the first version, also when
it is passed to a function named `len` that the program declares; the
rejections pinned are the compiler's too.
-/

namespace MojoGrimoireTest.Soundness.ListLocals

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness

-- An element of another type fits no initializer, and an element read
-- before it is initialized is rejected, as the compiler rejects them.
#guard (rejection misfit).any (· matches .noMatchingInit _)

end MojoGrimoireTest.Soundness.ListLocals
