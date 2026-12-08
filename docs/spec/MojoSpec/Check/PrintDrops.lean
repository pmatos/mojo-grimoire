import VersoManual
import MojoGrimoire.Check.PrintDrops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The drops around a printed literal" =>

:::moduleDocs (fingerprint := "15033982083080897831")
:::

The destruction of values puts drops around a literal argument of `print`;
they are checked once the operation's operands are read, when the literal is
built and before `print` writes. Both the print statement and `print` used
as a value check them there, after their arguments and getter loads.

:::readable MojoGrimoire.Check.checkPrintLiteralDrops (fingerprint := "15033982083080897831")
`checkPrintLiteralDrops` checks, for a wrapped literal argument of `print`, the call's pre-drops and the destruction of the places that die once the operation's operands are read; it does nothing for any other expression.
:::
