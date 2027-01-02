import VersoManual
import MojoGrimoire.Check.ForeignKinds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What C functions pass: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.foreignEvent
*Rule: a call of a C function.* A `String` cannot pass to a C function: the
call breaks a constraint of `external_call` (`violatedConstraint`), which shows
once the call can run. Any other call is noted with the kinds of its arguments
and of its result. A call that says with `num_fixed_args` how many of its
arguments are fixed is noted with the kinds of those, and with a mark that any
others may follow. A call of the system is no function, so two of them may pass
different kinds. Nothing is noted for a function that the program finds by a text while it runs.
:::

:::readable MojoGrimoire.Check.recordPrint
*Rule: the calls of `print`.* `print` calls six C functions (`writingCalls`),
`write` and `close` among them. It gives `close` a number of 32 bits. So a
program that prints and calls `close` itself with an `Int` is not valid.
:::

:::readable MojoGrimoire.Check.checkForeign
*Rule: one signature for each C function.* All calls of one C function in the
code that the program can reach pass the same kinds, in the same number and
order, and take a result of the same kind. The first call that differs from an
earlier one is `conflictingSignature`. Two calls of `snprintf` with
`num_fixed_args=3` may differ in all that comes after the third argument, but
one that says another number, or none, differs from both. A call of a C function
whose name is the symbol of a function that the program exports is also
`conflictingSignature`, whatever the call passes.
The writer of a struct that a program writes to a file descriptor calls `write` only when it,
or what it calls, writes a text (`writesSomeText`).
This is the last rule of all. A program
that breaks another one too is rejected for that.
:::

```pins
MojoGrimoire.Check.checkForeign 6899725341719226167

MojoGrimoire.Check.recordPrint 17800541153449297184

MojoGrimoire.Check.foreignEvent 4431702752804674448
```
