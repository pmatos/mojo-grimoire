import VersoManual
import MojoGrimoire.Comptime.Declared
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements for all values of the parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.repeatedConstants MojoGrimoire.Comptime.inOtherFile MojoGrimoire.Comptime.visitedType MojoGrimoire.Comptime.declaredStep MojoGrimoire.Comptime.declaredBlock
*Rule: compile-time statements in a declaration.* A body is checked once, for
all values of its parameters. Both branches of a `comptime if` must be valid,
unless its condition is known, and each may be the one that runs. A
`comptime for` may run any number of rounds, and the variable of the loop has an
unknown value. A `comptime assert` whose condition is known to be false ends the
path. A constant that a body declares is checked where it is first used, and
one that nothing uses after the bodies. In a file that
the main one imports an unused one is not checked.
:::

:::readable MojoGrimoire.Comptime.withRepeats MojoGrimoire.Comptime.blockNames MojoGrimoire.Comptime.repeatedMember
*Rule: a constant beside another declaration of its name.* In one block a
constant and a variable of one name, or two constants, are `duplicate` at the
second. A parameter counts as declared in the block that is the body of its
function, but not in the blocks inside it. The value of a constant is not looked
at then, and that of a variable is, first. A constant of the file is
`duplicate` beside any other declaration of its name, or when it is named
`std`. Neither a constant nor a parameter in brackets of a struct or a trait may
share its name with another member.
:::

:::readable MojoGrimoire.Comptime.signatureFacts
*Rule: claims in a signature.* The types of a signature may need the claims
that the `where` after it makes: the result of
`def f[n: Int]() -> S[n] where n > 0` may be an `S[n]` that needs `n > 0`.
Those of a struct are known in the types of its fields and in the signatures
of its methods.
:::

```pins
MojoGrimoire.Comptime.visitedType 14615814120556870511

MojoGrimoire.Comptime.declaredStep 14372443819767903345

MojoGrimoire.Comptime.declaredBlock 17895262583804425303

MojoGrimoire.Comptime.inOtherFile 16877179063336724805

MojoGrimoire.Comptime.withRepeats 8138232244251357354

MojoGrimoire.Comptime.repeatedConstants 13991011957259315855

MojoGrimoire.Comptime.blockNames 10620338399782375815

MojoGrimoire.Comptime.repeatedMember 17324604614517066535

MojoGrimoire.Comptime.signatureFacts 17738431650009342090
```
