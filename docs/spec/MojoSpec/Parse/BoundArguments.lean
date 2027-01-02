import VersoManual
import MojoGrimoire.Parse.BoundArguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "An origin left out inside brackets" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.boundArgument MojoGrimoire.Parse.layoutArgument
*Rule: an origin left out inside brackets.* Let `V` be a pointer, a view or a struct with an origin parameter, and let it
be an argument in the brackets of another type or of a function.

- Its name alone is a `typeMismatch` wherever it stands: `List[V]`, `Optional[V]`, `f[V]()`. So it is when a constant
  gives the name, `comptime W = V`, and when the value holds nothing.
- `V[_]` may stand in the type of a parameter, at any depth, also in that of a method, of a `lambda` and of a parameter
  of a function type. `xs: List[V[_]]` takes a list of views of any origin.
- Anywhere else `V[_]` is a `typeMismatch`: in the type of a variable, a field, a result or an `out` parameter, in a
  constant, and in the brackets of a call.

These errors come in the order of the types in the declaration. In `V[T, _]`, a name $`T` that nothing declares comes
first, as `unknownVariable`. The brackets of `size_of` and `align_of` are no brackets of a type, and have a rule of their
own (`MojoGrimoire.Check.layoutError?`).
:::

```pins
MojoGrimoire.Parse.boundArgument 9490673382736240190

MojoGrimoire.Parse.layoutArgument 6826322552908724427
```
