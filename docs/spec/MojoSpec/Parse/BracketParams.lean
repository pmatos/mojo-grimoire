import VersoManual
import MojoGrimoire.Parse.BracketParams
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of parameters in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.twoStars MojoGrimoire.Parse.readParams MojoGrimoire.Parse.boundNameOf MojoGrimoire.Parse.paramBoundOf MojoGrimoire.Parse.markInferred
*Definition: parameters in brackets.* A `def`, a `struct`, a `comptime` name, a `lambda` and a
function type have the same parameters in brackets. The parameters before `//` take their arguments
only from the arguments of a call. Those before a `/` take them by position only, and those
after `*`, or after a parameter `*ns`, by name only. So there is one `*` at most, and a parameter
`*ns` has no default value. Neither `//` nor `/` stands first.
A bound is one trait or several joined by `&`, and a function type that is
not `thin` is a trait there too.

Only in a function type may a parameter have no name: `def[Int](Int) thin -> Int` has one of the type
`Int`.
:::

:::readable MojoGrimoire.Parse.namesNoTrait
*Definition: a bound that joins other things than traits.* `A & B` as a bound is a composition of
traits when both may be traits. When one is the name of a type, a function or a constant
whose value is a literal, the bound is an expression with the operator `&`, which is an error of
that operator: `[T: Copyable & Int]` is `missingMethod`.
:::

```pins
MojoGrimoire.Parse.twoStars 6543026915955548496

MojoGrimoire.Parse.readParams 14042812125947903685

MojoGrimoire.Parse.boundNameOf 13129691992171224690

MojoGrimoire.Parse.paramBoundOf 15745974073224780590

MojoGrimoire.Parse.markInferred 9555874257694227439

MojoGrimoire.Parse.namesNoTrait 17634681122930743825
```
