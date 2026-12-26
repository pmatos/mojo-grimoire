import VersoManual
import MojoGrimoire.Parse.FittingBraces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Braces that fit no parameter" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.convertsBraces MojoGrimoire.Parse.fittingBraces
*Rule: braces that no initializer takes.* As the value of a variable they are `noMatchingInit`, and as an
argument a `typeMismatch`. But an argument whose braces hold something is `noMatchingInit` too
where they make a value that an `@implicit` initializer of the type takes, such as `{1, 2}` for one that takes a
`Set[Int]`: this conversion is chosen, and then cannot be made from braces. An initializer that takes a number or a
`String` counts as one that takes any braces of values.
:::

:::readable MojoGrimoire.Parse.openBraces
*Rule: braces for a type known by its traits.* With `def f[X: Sized](x: X)`, the braces of `f({1, 2})` are the set, and
those of `f({1: 2})` the dictionary, that they are by themselves, if that has the trait. Inside a generic
struct, whose parameter `X` is given, braces for an `X` first try the initializer that a trait of `X` asks for. An
argument that is neither is a `typeMismatch`.
:::

:::readable MojoGrimoire.Parse.sizedBraces?
*Rule: a size in braces.* Where a dictionary or a deque is expected, `{capacity = n}` is a
value with room for $`n` elements.
:::

```pins
MojoGrimoire.Parse.sizedBraces? 17669241847726559825

MojoGrimoire.Parse.fittingBraces 6836711197978059420

MojoGrimoire.Parse.convertsBraces 1979101124135659221

MojoGrimoire.Parse.openBraces 8063568336070798670
```
