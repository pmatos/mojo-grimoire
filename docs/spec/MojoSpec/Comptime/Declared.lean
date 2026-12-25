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
unless its condition is known, and each may be the one that runs. The errors of each
count for a `try` around it, known or not. A
`comptime for` may run any number of rounds, and the variable of the loop has an
unknown value. A `comptime assert` whose condition is known to be false ends the
path. A constant that a body declares is checked where it is first used, and
one that nothing uses after the bodies. In a file that
the main one imports an unused one is not checked.
:::

:::readable MojoGrimoire.Comptime.repeatsIn MojoGrimoire.Comptime.withRepeats MojoGrimoire.Comptime.blockNames MojoGrimoire.Comptime.repeatedMember
*Rule: a constant beside another declaration of its name.* In one block a
constant and a variable of one name, or two constants, are `duplicate` at the
second. A parameter counts as declared in the block that is the body of its
function, but not in the blocks inside it. The variable of a loop counts as
declared in the block of the loop, and that of a `comptime for` is a constant
there. The value of a constant is not looked at then, and that of a variable is,
first. A constant of the file is `duplicate` beside any other declaration of its
name, or when it is named `std`. Neither a constant nor a parameter in brackets of a struct or a trait may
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
MojoGrimoire.Comptime.visitedType 7720293290628459117

MojoGrimoire.Comptime.declaredStep 9752683695167230208

MojoGrimoire.Comptime.declaredBlock 9457157120498138452

MojoGrimoire.Comptime.inOtherFile 16877179063336724805

MojoGrimoire.Comptime.repeatsIn 7088461924107479269

MojoGrimoire.Comptime.withRepeats 4755212582118691927

MojoGrimoire.Comptime.repeatedConstants 13991011957259315855

MojoGrimoire.Comptime.blockNames 10620338399782375815

MojoGrimoire.Comptime.repeatedMember 17324604614517066535

MojoGrimoire.Comptime.signatureFacts 12958379613215613238
```
