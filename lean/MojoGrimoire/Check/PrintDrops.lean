import MojoGrimoire.Check.Ownership

/-!
The drops that elaboration puts around a literal argument of `print`, once
the operation's operands are read: the literal is built then, before
`print` writes, and its base places die then. Both the print statement and
`print` used as a value defer them this way.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Checks the drops that elaboration puts around the literal argument `e`
of `print`, once the operation's operands are read: the literal is built
then, before `print` writes, and its base places die then. -/
def checkPrintLiteralDrops (prog : Program) : Expr → CheckM Unit
  | .withDrops (inner@(.list ..)) pre early post => do
    checkPreCall prog inner pre
    let _ ← endDrops prog (early ++ post) .noneType
  | _ => pure ()

end MojoGrimoire.Check
