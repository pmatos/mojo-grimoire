import VersoManual
import MojoGrimoire.Parse.SmallCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls that stand for an expression: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.smallCalls MojoGrimoire.Parse.bracketGroup MojoGrimoire.Parse.commaParts MojoGrimoire.Parse.namedPart
*Definition: a call that stands for an expression.* Some functions of the library
take all of their arguments in brackets. A call of one of the functions below
stands for an expression that is known without the rest of the program, if the
file imports the function and gives its name to nothing else.
:::

:::readable MojoGrimoire.Parse.platformValue
*Rule: `platform_map`.* `platform_map["name", linux=a, macos=b]()` of
`std.sys.info` is $`a`, since programs run on Linux. The two values have to be of
one type. Without a value for Linux the call is a `violatedConstraint` where the
program reaches it.
:::

:::readable MojoGrimoire.Parse.functionNameValue
*Rule: `get_function_name`.* `get_function_name[f]()` of `std.reflection` is the
name of the function $`f` as it is declared. It has no meaning here for a
function with more than one declaration, or for one that a parameter holds.
:::

:::readable MojoGrimoire.Parse.limitValue MojoGrimoire.Parse.limitFunctions
*Rule: the limits of a type of numbers.* The functions of `std.utils.numerics`
take a `DType` $`d` in brackets:

- `max_finite[d]()` and `min_finite[d]()` are the greatest and the least finite
  number of the type, and `True` and `False` for `DType.bool`;
- `max_or_inf[d]()` and `min_or_neg_inf[d]()` are the greatest and the least
  value of the type, an infinity for a type of floating-point numbers;
- `inf[d]()`, `neg_inf[d]()` and `nan[d]()` are the values of those names, and a
  `violatedConstraint` for another type.

Here $`d` has to be written out, as `DType.float32` or `.float32`.
:::

```pins
```
