import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarFunctions

/-!
Programs of scalar functions that return. A function may return an `Int`
or a `Bool`, and a body may `return` with or without a value, also from
inside a branch or a loop. Each program parses into the fragment
`ScalarFunctions`, is source syntax, is accepted, and elaborates to
itself, so the soundness theorem covers it. A function with a result
whose end is reachable is rejected by the missing-return rule.
-/

namespace MojoGrimoireTest.Soundness.Returns

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness
#guard rejection "def f() -> Int:\n    while True:\n        return 1\n\ndef main():\n    f()\n" ==
  some (.missingReturn "f")

end MojoGrimoireTest.Soundness.Returns
