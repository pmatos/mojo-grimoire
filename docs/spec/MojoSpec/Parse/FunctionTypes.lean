import VersoManual
import MojoGrimoire.Parse.FunctionTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The parts of a function type: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.abiEffect MojoGrimoire.Parse.effects
*Definition: effects.* `raises`, with the type of the errors or without, `abi("…")` and, in a
function type, `thin` stand in any order, each at most once. What has the
conventions of C cannot be marked `raises`.
:::

:::readable MojoGrimoire.Parse.claimsOf
*Definition: claims.* There may be several, `where a where b`. A claim may have a message, a
string literal: `where (n > 0, "too small")`, or `where n > 0 else "too small"`. Only the text of an
error shows it.
:::

:::readable MojoGrimoire.Parse.functionTrait MojoGrimoire.Parse.openFunctionText
*Definition: the name of a function type.* A function type that is not `thin` is a trait, whose name
is its text. A function type with parameters in brackets or with a claim is named by
its text too, `thin` or not.
:::

```pins
MojoGrimoire.Parse.abiEffect 2234155583639611677

MojoGrimoire.Parse.effects 6701622690528043456

MojoGrimoire.Parse.claimsOf 3530176365330693264

MojoGrimoire.Parse.functionTrait 17049494224781683363

MojoGrimoire.Parse.openFunctionText 4776913971624155687
```
