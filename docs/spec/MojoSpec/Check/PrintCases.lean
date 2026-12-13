import VersoManual
import MojoGrimoire.Check.PrintCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The cases of print" =>

:::moduleDocs
:::

The statement prepares and checks its arguments, rechecks their delayed
loads, and checks the drops that the destruction of values puts around a
literal argument once the operation's operands are read, when the literal
is built and before `print` writes; any other argument has none. Used as
a value, `print` writes a string literal as it is, and checks any other
value by reference at a type it writes; it checks no arguments when it has
none, and otherwise its first, marks it, and then the rest. Each fact
below states one case.

:::readable MojoGrimoire.Check.checkPrintArg_str MojoGrimoire.Check.lateLocs_str MojoGrimoire.Check.literalLocs_str MojoGrimoire.Check.getterHasCleanup_str
A string literal in a print statement supplies text directly. It needs no type check, has no place or element to read later and leaves no getter to clean up.
:::

:::readable MojoGrimoire.Check.checkSimple_print MojoGrimoire.Check.checkPrintLiteralDrops_wrapped MojoGrimoire.Check.checkPrintLiteralDrops_other MojoGrimoire.Check.printArg_str MojoGrimoire.Check.printArg_wrapped MojoGrimoire.Check.printArg_value MojoGrimoire.Check.printArgs_nil MojoGrimoire.Check.printArgs_cons
The statement checks the print arguments' delayed loads and the drops that
the destruction of values puts around a literal argument once the
operation's operands are read, when the literal is built and before
`print` writes. Used as a value, `print` writes a string literal as it is;
any other expression is checked by reference at a type it can write;
`print` checks no arguments when it has none, and otherwise its first,
marks it, and then the rest. In both forms, an argument's own error
precedes a failure to infer the pack. An unresolved literal precedes
implicit copies. A literal takes its elements after all arguments have
been evaluated.
:::

```pins
MojoGrimoire.Check.checkPrintArg_str 17065365406941618290

MojoGrimoire.Check.lateLocs_str 2166874880290685472

MojoGrimoire.Check.literalLocs_str 14011748149537287469

MojoGrimoire.Check.getterHasCleanup_str 7634362600447628442

MojoGrimoire.Check.checkSimple_print 9759666646670164456

MojoGrimoire.Check.checkPrintLiteralDrops_wrapped 11407703051679316257

MojoGrimoire.Check.checkPrintLiteralDrops_other 1490037919314435486

MojoGrimoire.Check.printArg_str 10628456131514170704

MojoGrimoire.Check.printArg_wrapped 2747082128464063332

MojoGrimoire.Check.printArg_value 9917941911087353982

MojoGrimoire.Check.printArgs_nil 10574421854053784635

MojoGrimoire.Check.printArgs_cons 14164964898502444617
```
