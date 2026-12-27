import VersoManual
import MojoGrimoire.Parse.PatternReads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "When a pattern reads a part" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TestKey MojoGrimoire.Parse.PatternTest MojoGrimoire.Parse.PatternMeaning MojoGrimoire.Parse.PatternM MojoGrimoire.Parse.testNever MojoGrimoire.Parse.unshared
*Definition: tests.* A test asks which case a part of the subject has, or
whether the part satisfies a condition such as `part == e`. Alternatives
`p | q` are one test, which holds when the tests of `p` do or else those of
`q`. The tests for a case and for a literal have a *key*, by which
neighbouring cases of a `match` share them. Reading a part is a step among the
tests, which never fails.
:::

:::readable MojoGrimoire.Parse.isLiteral MojoGrimoire.Parse.isShared MojoGrimoire.Parse.PatternTest.literally MojoGrimoire.Parse.PatternTest.allLiterally
*Definition: literals in tests.* A literal is a number, a `Bool`, a string or a
negative number. Neighbouring cases do not share the test for a negative number.
When the subject is itself a literal, the two are compared as literals are.
:::

:::readable MojoGrimoire.Parse.Matched
*Definition: which values match.* To know whether a `match` is complete, a
pattern counts by the values that it matches: all, those of one case, those
whose parts match, or those of either side. A test for equality other than
with `True` and `False` counts for none.
:::

:::readable MojoGrimoire.Parse.PartChoice MojoGrimoire.Parse.bothNames
*Definition: the parts that names stand for.* Each name of a pattern stands for
one part of the subject. With `p | q` it depends on the side that matched.
:::

:::readable MojoGrimoire.Parse.Reach MojoGrimoire.Parse.Reach.field MojoGrimoire.Parse.Reach.inside MojoGrimoire.Parse.hiddenRead MojoGrimoire.Parse.TyEnv.makesNew
*Definition: parts that are read.* Most parts of a subject are places, and a
test looks at them where they are. An element that the `__getitem__` of a struct
returns by value, and the slice for the `*` of a list pattern, are new values:
the pattern has to *read* them, by a call, and holds what it has read until its
last use. An element that the method returns by reference is asked for once and
then looked at where it is.
:::

:::readable MojoGrimoire.Parse.Reach.named
*Rule: naming what is read.* A name reads its part as a test does. `var a` is
then the value itself, with no copy. `ref a` for a new value that is passed in
registers is an `escapingReference`.
:::

:::readable MojoGrimoire.Parse.PatternTest.looksInto MojoGrimoire.Parse.namesRead MojoGrimoire.Parse.PatternTest.reading MojoGrimoire.Parse.PatternTest.allReading MojoGrimoire.Parse.Reach.reading MojoGrimoire.Parse.placeRoot? MojoGrimoire.Parse.usedOnce MojoGrimoire.Parse.readTypes
*Rule: when an element is read.* A pattern reads an element where a test first
looks at it, or a name stands for it, and not before. So in `case [1, a]` the
second element is read only when the first equals 1, and `_` reads nothing. An
element is read once for all tests and names of one alternative. In the pattern
`1 | 2` each side reads it again, since what a side of `|` has read is gone
after it.

A new tuple or `Optional` whose parts are all passed in registers lasts for one
use. A pattern that looks at it twice is an `uninitializedUse`.
:::

:::readable MojoGrimoire.Parse.Reach.alternative MojoGrimoire.Parse.placedIn MojoGrimoire.Parse.newVar?
*Rule: names of what an alternative reads.* A plain name or a `ref` name in `p | q` cannot stand for a
new value that `p` or `q` reads inside the subject: that is an
`uninitializedUse`. But `var a` for all of a new value can. Its variable is declared before the alternatives, and the one that
reads the element fills it. For an element that is returned by reference the name asks
for it again.
:::

:::readable MojoGrimoire.Parse.PatternTest.renamed MojoGrimoire.Parse.PatternTest.renamed.inVar MojoGrimoire.Parse.PatternTest.allRenamed MojoGrimoire.Parse.sharedVars MojoGrimoire.Parse.PatternMeaning.beside MojoGrimoire.Parse.eitherOf
*Definition: one variable for a name in every alternative.* In `[1, var a] | [var a, 2]` both alternatives fill the same variable. When the first one has filled it and then
fails, the second one replaces its value.
:::

```pins
MojoGrimoire.Parse.newVar? 650015065486768776

MojoGrimoire.Parse.PatternTest.renamed 13148570856880767775

MojoGrimoire.Parse.PatternTest.renamed.inVar 6332745828408476340

MojoGrimoire.Parse.PatternTest.allRenamed 9736342682466746177

MojoGrimoire.Parse.sharedVars 13426357650128592429

MojoGrimoire.Parse.PatternMeaning.beside 15512456793261150154

MojoGrimoire.Parse.eitherOf 16007786088002092453

MojoGrimoire.Parse.TestKey 2375457687866925151

MojoGrimoire.Parse.PatternTest 18045254182573527810

MojoGrimoire.Parse.PatternMeaning 17280596754082003828

MojoGrimoire.Parse.PatternM 843466496380734765

MojoGrimoire.Parse.testNever 15074480096768119640

MojoGrimoire.Parse.unshared 15314197894951008164

MojoGrimoire.Parse.isLiteral 5641594443303498916

MojoGrimoire.Parse.isShared 1742741028821432265

MojoGrimoire.Parse.PatternTest.literally 5915417560784590005

MojoGrimoire.Parse.PatternTest.allLiterally 15295393255416830229

MojoGrimoire.Parse.Matched 4664313712460048040

MojoGrimoire.Parse.PartChoice 3364515434906637276

MojoGrimoire.Parse.bothNames 9279376186014872310

MojoGrimoire.Parse.Reach 15317215941590612151

MojoGrimoire.Parse.Reach.field 13375025249091121871

MojoGrimoire.Parse.Reach.inside 14850285174227127233

MojoGrimoire.Parse.hiddenRead 6729179166382770034

MojoGrimoire.Parse.TyEnv.makesNew 15700491499057387766

MojoGrimoire.Parse.Reach.named 2642358665312153982

MojoGrimoire.Parse.PatternTest.looksInto 6562557953438795226

MojoGrimoire.Parse.namesRead 17324655382781434532

MojoGrimoire.Parse.PatternTest.reading 5067945026723903948

MojoGrimoire.Parse.PatternTest.allReading 8574638224631992306

MojoGrimoire.Parse.Reach.reading 14054685236134674299

MojoGrimoire.Parse.placeRoot? 18151762703748451511

MojoGrimoire.Parse.usedOnce 7204666242579325629

MojoGrimoire.Parse.readTypes 17186002103116499012

MojoGrimoire.Parse.Reach.alternative 1853146235265492970

MojoGrimoire.Parse.placedIn 6533223945535569967
```
