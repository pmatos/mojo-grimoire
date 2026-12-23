import VersoManual
import MojoGrimoire.Parse.Functions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of the prelude's functions" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TypedArg MojoGrimoire.Parse.argumentFor MojoGrimoire.Parse.callFor
*Rule: the type of the arguments.* The first argument gives the type $`T` of
a call of `min`, `max`, `round`, `divmod` and `pow`: a literal has the type
that a variable holding it has. Every later argument for a parameter of type
$`T` has that type or converts to it, as a literal does, or a value that an
`@implicit` initializer of $`T` takes. So `min(a, 1)` is a call for an `Int8`
named `a`, and `min(1, a)` is `noMatchingInit`. The type that the context
expects does not count.
:::

:::readable MojoGrimoire.Parse.comparedAndCopied MojoGrimoire.Parse.walksTruths MojoGrimoire.Parse.walksTruths.boolable MojoGrimoire.Parse.ordersValues MojoGrimoire.Parse.TyEnv.sortCall MojoGrimoire.Parse.TyEnv.fittingCall
*Rule: the types that each function takes.*

- `min` and `max` take one or more values of a type that is `Comparable`
  and `Copyable`.
- `abs` takes a number, or a value of a struct that is `Absable`.
- `round` takes a number, and may take an `Int`, the number of digits.
- `divmod` takes two numbers of one type, and `pow` takes three integers of
  one type. `pow` of two numbers is the operator `**`.
- `swap` takes two places of one type.
- `any` and `all` take a range, a list or an array whose elements can be
  tested for truth, or one number.
- `hex`, `bin` and `oct` take an integer or a `Bool`, which counts as 0
  or 1.
- `repr` takes a value that `print` can write.
- `sort` takes a list or an array in a place that can change. Its elements
  are `Copyable`, and `Comparable` unless a function follows, which takes two
  of them by `read`, gives a `Bool` and does not raise.
:::

:::readable MojoGrimoire.Parse.TyEnv.functionCall
*Rule: a call that no declaration takes.* It is `noMatchingInit`, except for
a function with one declaration, whose error names the argument
that does not fit. A call whose first argument is a vector is an operation on
vectors (`vectorFunction`). A function that the program declares hides the prelude's
function of its name.
:::

:::readable MojoGrimoire.Parse.typedFunctions MojoGrimoire.Parse.explicitFunction
*Rule: a type written in brackets.* `max[T](x, y)`, and `min`, `abs`,
`divmod`, `swap`, `any`, `all` and `repr` in the same way, name the type of all the arguments,
which convert to it. Anything but a type in the brackets is
`noMatchingInit`, and so are brackets after any other function here.
:::

```pins

MojoGrimoire.Parse.TypedArg 15283891667462560220

MojoGrimoire.Parse.argumentFor 16241877354949730584

MojoGrimoire.Parse.callFor 13830911149749921173

MojoGrimoire.Parse.comparedAndCopied 6803416800013404509

MojoGrimoire.Parse.walksTruths 16557715137105594365

MojoGrimoire.Parse.walksTruths.boolable 16006778908218452103

MojoGrimoire.Parse.ordersValues 4245216171446252594

MojoGrimoire.Parse.TyEnv.sortCall 44528573717903064

MojoGrimoire.Parse.TyEnv.fittingCall 16355249448224599217

MojoGrimoire.Parse.TyEnv.functionCall 4023101286866692016

MojoGrimoire.Parse.typedFunctions 4584343389527028184

MojoGrimoire.Parse.explicitFunction 10219315525203695483
```
