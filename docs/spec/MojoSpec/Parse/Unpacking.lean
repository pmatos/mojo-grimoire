import VersoManual
import MojoGrimoire.Parse.Unpacking
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of unpacking" =>

:::moduleDocs
:::

A pattern on the left of `=`, or after `for`, names the parts of a tuple.

:::readable MojoGrimoire.Parse.unpackPart MojoGrimoire.Parse.unpackPart? MojoGrimoire.Parse.stmtPart? MojoGrimoire.Parse.partsOf MojoGrimoire.Parse.patternSplit
*Definition: the parts of a tuple.* `var a, b = e` stands for a hidden
variable that holds the tuple, and one statement for each part in the order
of the text: `a` takes the element 0 of the hidden variable and `b` the
element 1. The statements of one pattern are those that take an element of
such a variable, right after the one that declares it.
:::

:::readable MojoGrimoire.Parse.PatternKind MojoGrimoire.Parse.PatternKind.bind MojoGrimoire.Parse.assigns
*Definition: what a pattern binds.* A `var` pattern declares a variable for
each name, a `ref` pattern binds a reference to each element, and a pattern
with neither assigns each element to a place that exists. The name `_`
takes an element and binds nothing.
:::

:::readable MojoGrimoire.Parse.unpackInto MojoGrimoire.Parse.unpackDepth MojoGrimoire.Parse.unpackStmts
*Definition: nested patterns.* In `var a, (b, c) = e` the second element is
taken into a hidden variable of its own, and `b` and `c` are the parts of
that one. The parts of a nested pattern are taken after all of those of the
pattern around it. `var a, b: Tuple[A, B] = e` gives the tuple its type.
:::

```pins

MojoGrimoire.Parse.unpackPart 348402403012116638

MojoGrimoire.Parse.unpackPart? 12365685152128548000

MojoGrimoire.Parse.stmtPart? 16008985395910167922

MojoGrimoire.Parse.partsOf 13648387943634801819

MojoGrimoire.Parse.patternSplit 16231495624518330629

MojoGrimoire.Parse.PatternKind 15555986247475973936

MojoGrimoire.Parse.PatternKind.bind 6020743681864461884

MojoGrimoire.Parse.assigns 2172309774217132749

MojoGrimoire.Parse.unpackInto 13622745543941428391

MojoGrimoire.Parse.unpackDepth 343848799940353595

MojoGrimoire.Parse.unpackStmts 15198152028259835778
```
