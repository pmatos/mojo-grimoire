import MojoGrimoire.Check.State

/-!
The room beside the case of an `enum` (#1810). A decorator `@align` can ask for
more bytes than the number of the case fills. The comparison of two such values
is no valid instance, so a program that reads which case one has is rejected.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Rejects a read of which case the value at `p`, of the type `t`, has when `t`
is an `enum` with room beside that (#1810), once the function is instantiated. -/
def requireNoRoom (prog : Program) (t : Ty) : CheckM Unit := do
  let .struct s := t | return
  if (prog.cases.find? (·.name == s)).any (!·.union) && ((prog.decorators.lookup s).bind alignmentOf).any (· > 1) then
    instThrow (.violatedConstraint t "align")

end MojoGrimoire.Check
