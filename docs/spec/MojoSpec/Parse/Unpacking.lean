import VersoManual
import MojoGrimoire.Parse.Unpacking
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of unpacking" =>

:::moduleDocs
:::

A pattern on the left of `=`, or after `for`, names the parts of a tuple, or the elements of a sequence.

:::readable MojoGrimoire.Parse.unpackPart MojoGrimoire.Parse.unpackPart? MojoGrimoire.Parse.stmtPart? MojoGrimoire.Parse.partsOf MojoGrimoire.Parse.patternOwner? MojoGrimoire.Parse.patternSplit
*Definition: the parts of a tuple.* `var a, b = e` stands for a hidden
variable that holds the tuple, and one statement for each part in the order
of the text: `a` takes the element 0 of the hidden variable and `b` the
element 1. The statements of one pattern are those that take an element of
such a variable, or test how many it has, right after the one that declares it.
:::

:::readable MojoGrimoire.Parse.PatternKind MojoGrimoire.Parse.PatternKind.bind MojoGrimoire.Parse.assigns
*Definition: what a pattern binds.* A `var` pattern declares a variable for
each name, a `ref` pattern binds a reference to each element, and a pattern
with neither assigns each element to a place that exists. The name `_`
takes an element and binds nothing.
:::

:::readable MojoGrimoire.Parse.varPart MojoGrimoire.Parse.refPart
*Definition: a part with a word of its own.* In `a, var b = e` the pattern
assigns to the place $`a`, and the `var` before $`b` declares $`b` alone. A
`ref` before a part binds that part alone. Before a nested pattern, a `var`
declares each of its names.
:::

:::readable MojoGrimoire.Parse.elementsPart MojoGrimoire.Parse.starPart MojoGrimoire.Parse.starIndex MojoGrimoire.Parse.itemPart MojoGrimoire.Parse.restItems MojoGrimoire.Parse.lengthTest
*Definition: the parts of a sequence.* `var [a, *b, c] = e` stands for a hidden
variable that holds the sequence, a test of its length, and one statement for
each part. `a` takes the first element and `c` the last. `*b`, which stands at
most once, takes the elements between.
:::

:::readable MojoGrimoire.Parse.unpackInto MojoGrimoire.Parse.elementsInto MojoGrimoire.Parse.partInto MojoGrimoire.Parse.unpackDepth MojoGrimoire.Parse.unpackStmts MojoGrimoire.Parse.takesParts MojoGrimoire.Parse.elementStmts
*Definition: nested patterns.* In `var a, (b, c) = e` the second element is
taken into a hidden variable of its own, and `b` and `c` are the parts of
that one. The parts of a nested pattern are taken where it stands, before the
part that follows it. `var a, b: Tuple[A, B] = e` gives the tuple its type.
In the pattern of a `for`, a `_` beside parts that all leave the tuple leaves it too.
:::

:::readable MojoGrimoire.Parse.chainedName MojoGrimoire.Parse.chainedValue
*Definition: a sequence in a chain.* In `a = [b, c] = e` one more hidden variable
holds the value of $`e`, which the pattern takes apart and $`a` takes whole.
:::

:::readable MojoGrimoire.Parse.lateTarget MojoGrimoire.Parse.lateValue MojoGrimoire.Parse.latePlace
*Definition: a place that is found late.* In `var f(x) = e` the call finds a place
that exists, and the `var` declares nothing, but it makes the call run
after $`e`. Such a target carries a mark until its place is found.
:::

:::readable MojoGrimoire.Parse.namedBraces MojoGrimoire.Parse.askedBraces MojoGrimoire.Parse.unnamedBraces
*Definition: braces with names as a target.* `{x=a}` says no type of what it
makes. As a target it is no place, whatever the names in it are.
:::

:::readable MojoGrimoire.Parse.loopTest
*Rule: a length that a `for` tests.* The length of a pattern in brackets is tested in each round of the
loop. A `for` with `ref` binds its names to places, and one without may name a value.
:::

```pins
MojoGrimoire.Parse.unpackPart 6233885443087014337

MojoGrimoire.Parse.unpackPart? 12578709570838182157

MojoGrimoire.Parse.stmtPart? 3139491156050859055

MojoGrimoire.Parse.partsOf 17866528824818765070

MojoGrimoire.Parse.patternSplit 10256305255786933202

MojoGrimoire.Parse.PatternKind 15555986247475973936

MojoGrimoire.Parse.PatternKind.bind 16710540365558773094

MojoGrimoire.Parse.assigns 7140273803455567890

MojoGrimoire.Parse.unpackInto 12102369809528781263

MojoGrimoire.Parse.unpackDepth 2000401905097686928

MojoGrimoire.Parse.unpackStmts 4918982978715944948

MojoGrimoire.Parse.varPart 5390914685092142969

MojoGrimoire.Parse.refPart 15702186107570295399

MojoGrimoire.Parse.patternOwner? 1664142216086075804

MojoGrimoire.Parse.elementsPart 12643092349911130230

MojoGrimoire.Parse.starPart 13201311692068146813

MojoGrimoire.Parse.starIndex 5137824958590695898

MojoGrimoire.Parse.itemPart 8175603083716693314

MojoGrimoire.Parse.restItems 17637006595914249007

MojoGrimoire.Parse.lengthTest 10453305861665893974

MojoGrimoire.Parse.elementsInto 18110007235744542689

MojoGrimoire.Parse.partInto 5341564289976863722

MojoGrimoire.Parse.elementStmts 9130390213761867866

MojoGrimoire.Parse.chainedName 11632270621774120353

MojoGrimoire.Parse.chainedValue 3111289482345927184

MojoGrimoire.Parse.lateTarget 16723551096227643736

MojoGrimoire.Parse.lateValue 5749082410969186710

MojoGrimoire.Parse.latePlace 5090570438043685843

MojoGrimoire.Parse.namedBraces 3594217014335938839

MojoGrimoire.Parse.unnamedBraces 5567192101442066624

MojoGrimoire.Parse.askedBraces 2455685506471304995

MojoGrimoire.Parse.takesParts 10751569577149141136

MojoGrimoire.Parse.loopTest 9618817267736691188
```
