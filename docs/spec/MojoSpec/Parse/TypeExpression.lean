import VersoManual
import MojoGrimoire.Parse.TypeExpression
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Expressions in the place of a type: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isTypeExpression MojoGrimoire.Parse.startsNoType MojoGrimoire.Parse.goesOnAfterType MojoGrimoire.Parse.expressionAsType MojoGrimoire.Parse.typeOrExpression
*Rule: any expression stands for a type.* Where a type is expected, as after
`x:`, after `->` or in `List[…]`, any expression may stand:
$$`\mathit{annotation} ::= \mathit{type} \mid e`
So `x: Int if big else Bool` picks one of two types, and `x: 1 + 1` is well formed,
with an error of its meaning. What reads as a type is one, unless an operator,
a parenthesis, a bracket or a word such as `if` goes on after it. A string, a
`-`, `True` or `var` begins no type, but an expression.
A `&` after the result of a function's type joins that type to a trait, as in
`def(Int) -> Int & Copyable`.
:::

:::readable MojoGrimoire.Parse.memberOfType
*Rule: the member of a type.* `List[Int].T` is the type `Int` that the parameter `T` has, as
for an array, an `Optional` and a view. Any other member is kept for its error.
:::

```pins

MojoGrimoire.Parse.isTypeExpression 17574304678563685724

MojoGrimoire.Parse.startsNoType 8154683213498832120

MojoGrimoire.Parse.goesOnAfterType 8260850694207305695

MojoGrimoire.Parse.expressionAsType 6010622337313572941

MojoGrimoire.Parse.typeOrExpression 4776519610121003354

MojoGrimoire.Parse.memberOfType 8837598511422581403
```
