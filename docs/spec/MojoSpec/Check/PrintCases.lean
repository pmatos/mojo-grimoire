import VersoManual
import MojoGrimoire.Check.PrintCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The cases of print" =>

:::moduleDocs (fingerprint := "12715210145383557910")
:::

The statement prepares and checks its arguments, rechecks their delayed
loads, and checks the drops that the destruction of values puts around a
literal argument once the operation's operands are read, when the literal
is built and before `print` writes; any other argument has none. Used as
a value, `print` writes a string literal as it is, and checks any other
value by reference at a type it writes; it checks no arguments when it has
none, and otherwise its first, marks it, and then the rest. Each fact
below states one case.

:::readable MojoGrimoire.Check.checkSimple_print MojoGrimoire.Check.checkPrintLiteralDrops_wrapped MojoGrimoire.Check.checkPrintLiteralDrops_other MojoGrimoire.Check.printArg_str MojoGrimoire.Check.printArg_wrapped MojoGrimoire.Check.printArg_value MojoGrimoire.Check.printArgs_nil MojoGrimoire.Check.printArgs_cons (fingerprint := "6801750664172092626")
The statement checks the print arguments' delayed loads and the drops that
the destruction of values puts around a literal argument once the
operation's operands are read, when the literal is built and before
`print` writes. Used as a value, `print` writes a string literal as it is;
any other expression is checked by reference at a type it can write;
`print` checks no arguments when it has none, and otherwise its first,
marks it, and then the rest.
:::
