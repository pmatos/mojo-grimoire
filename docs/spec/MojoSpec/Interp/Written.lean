import VersoManual
import MojoGrimoire.Interp.Written
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Written`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The arguments of a write: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.Written MojoGrimoire.Interp.withTexts MojoGrimoire.Interp.writtenArgs MojoGrimoire.Interp.writtenTemps MojoGrimoire.Interp.Written.value
*Definition: the arguments of a write.* The arguments are evaluated in order and
then read in the rounds of a call, a place without a copy. A value that an
argument of `print`, `String` or `write` makes is a temporary: it is destroyed once
the text is written, after the line comes out, the last made first. A literal is
made after every argument is evaluated.

*Rule: an argument that raises.* Nothing is written then. The values that the
arguments before it made die, the last made first, and so does each temporary
that their evaluation filled. In `print(mk(1), same(mk(2)), num())`, where
`num` raises, the value of `mk(2)` dies before that of `mk(1)`, and both
before a handler runs.
:::

:::readable MojoGrimoire.Interp.writtenParts MojoGrimoire.Interp.Written.output MojoGrimoire.Interp.writtenLine
*Definition: the text of a write.* `print` evaluates its operands in order,
then reads them, and writes the line of their values
narrowed to their type, and of its string literals as they are, separated
by spaces, piece by piece (the section on writers). The line goes to the file that the call names (`Written.output`), or
else to the number 1. Nothing of it is held back, so `flush=True` changes nothing. A `flush` that is no literal is
evaluated in its place among the arguments. The String constructor reads the same writable operands
with the same timing and joins their text with no separator. It writes all
of them to a counter, to find the length of the text, and then writes them again, so a
`print` inside `write_to` comes out twice. A text of more than 23 bytes
is then written to a buffer, not to a `String` (the section on writers).
:::

:::readable MojoGrimoire.Interp.endWritten
*Rule: the end of a write.* Once the text is written, what the arguments made
dies, and then the variables whose last use was among them. When the evaluation of an
argument filled a temporary of its own, as `same(mk(2))` does, all of these die
together, the last made first, as after any other call.
:::

```pins
MojoGrimoire.Interp.Written 8470012635026874434

MojoGrimoire.Interp.withTexts 2518964596092595367

MojoGrimoire.Interp.writtenArgs 3511212032218956404

MojoGrimoire.Interp.writtenTemps 17880175170658154806

MojoGrimoire.Interp.Written.value 12968925437488313329

MojoGrimoire.Interp.writtenParts 9411293297850018739

MojoGrimoire.Interp.writtenLine 11067941827705394700

MojoGrimoire.Interp.endWritten 7205836696309732677

MojoGrimoire.Interp.Written.output 16591826927733059123
```
