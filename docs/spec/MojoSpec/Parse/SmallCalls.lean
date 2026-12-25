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

:::readable MojoGrimoire.Parse.abortTexts
*Rule: a message with holes.* `abort(t"…")` takes the text of the t-string, though
another function with a parameter of the type `String` takes no t-string.
:::

:::readable MojoGrimoire.Parse.platformValue MojoGrimoire.Parse.platformParts
*Rule: `platform_map`.* `platform_map["name", linux=a, macos=b]()` of
`std.sys.info` is $`a`, since programs run on Linux. The two values have to be of
one type. Without a value for Linux the call is a `violatedConstraint` where the
program reaches it. Another keyword is `unexpectedKeyword`, and a second value
without a name `arityMismatch`.
:::

:::readable MojoGrimoire.Parse.functionNameValue MojoGrimoire.Parse.handleQuestion
*Rule: `get_function_name`.* `get_function_name[f]()` of `std.reflection` is the
name of the function $`f` as it is declared. Where $`f` is not a function declared
once, this and `get_linkage_name[f]()` are questions of `reflect_fn[f]`.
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
MojoGrimoire.Parse.smallCalls 1771834793499973143

MojoGrimoire.Parse.bracketGroup 5837356862632227375

MojoGrimoire.Parse.commaParts 10793993123061238629

MojoGrimoire.Parse.namedPart 597366318737487674

MojoGrimoire.Parse.platformValue 217666086789342455

MojoGrimoire.Parse.functionNameValue 7651416807765652785

MojoGrimoire.Parse.limitValue 1050056050542779512

MojoGrimoire.Parse.limitFunctions 16492915812145230400

MojoGrimoire.Parse.abortTexts 1423690932666063197

MojoGrimoire.Parse.platformParts 14649617757779623902

MojoGrimoire.Parse.handleQuestion 16859873582187215906
```
