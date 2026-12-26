import VersoManual
import MojoGrimoire.Check.FunctionKeys
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function types as type arguments: readable blocks" =>

:::moduleDocs
:::

A generic function takes a function as any other value: `gen(f)` runs the
instance `gen[def(Int) thin -> Int]`.

:::readable MojoGrimoire.Check.tyKey MojoGrimoire.Check.noneKey MojoGrimoire.Check.functionKey MojoGrimoire.Check.saysAll MojoGrimoire.Check.paramsSayAll
*Definition: the name of a type argument.* An instance is named by the text of its type arguments, `Span[Int]` for a
view whatever its origin is. The type of `None`, which a call may give to a type parameter, is
another than `NoneType` and has a name that no program can write. A function type is a type argument under
its text, with the names of its parameters, their conventions `mut` and `var`, the
marks `*` and `/`, default values, and whether it raises. It has no name when a
parameter takes any number of arguments, when it follows the conventions of another
language, or when a part has a type with origins, but for `StringSpan`.
:::

:::readable MojoGrimoire.Check.functionOfKey? MojoGrimoire.Check.closed MojoGrimoire.Check.paramsOfTexts?
*Definition: the function type of a name.* `def(Int, mut b: String) thin raises -> Bool`
names the type of the functions that take an `Int` and a `String` that they may change,
may raise, and give a `Bool`. `raises` may stand before or after `thin`. Without
`thin` the text names a trait and no type. A parameter after `*` takes an argument by
its name alone, and one before `/` by its position alone.
:::

```pins
MojoGrimoire.Check.tyKey 17341603984683087732

MojoGrimoire.Check.functionKey 14594947524669283667

MojoGrimoire.Check.saysAll 3526690731778668893

MojoGrimoire.Check.paramsSayAll 5540341198856820486

MojoGrimoire.Check.functionOfKey? 17706158701361118846

MojoGrimoire.Check.closed 7701716489322153629

MojoGrimoire.Check.paramsOfTexts? 257244147366054963

MojoGrimoire.Check.noneKey 12434433616797295524
```
