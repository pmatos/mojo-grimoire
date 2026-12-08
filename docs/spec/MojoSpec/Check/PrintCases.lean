import VersoManual
import MojoGrimoire.Check.PrintCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What validation does with print, case by case" =>

:::moduleDocs (fingerprint := "16325585372499541726")
:::

`print` prepares and checks its arguments, rechecks their delayed loads,
and checks what the destruction of values puts around a literal argument
once the operation's operands are read. Each fact below states one case.

:::readable MojoGrimoire.Check.checkSimple_print MojoGrimoire.Check.checkPrintLiteralDrops_wrapped MojoGrimoire.Check.checkPrintLiteralDrops_other (fingerprint := "12475965162232784694")
`print` prepares and checks its arguments, rechecks their delayed loads,
and checks the drops that the destruction of values puts around a literal
argument once the operation's operands are read, when the literal is built
and before `print` writes; any other argument has none.
:::
