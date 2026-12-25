import VersoManual
import MojoGrimoire.Parse.ListCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The operators of a list" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TypedArg MojoGrimoire.Parse.TyEnv.listArgument MojoGrimoire.Parse.innermost MojoGrimoire.Parse.TyEnv.listFunction
*Rule: the arguments.* A literal takes the type of the parameter, and
another value converts to it as an argument does. A parameter that borrows
leaves `x^` alive. When the elements lack what the operation needs of them,
the call is `violatedConstraint`, once its arguments are typed. When they are
of a type parameter, or are lists of it, a bound that is missing is only not
proven, `unprovenConstraint`.
:::

:::readable MojoGrimoire.Parse.TyEnv.listOperation
*Rule: the operators.* When the left operand is a list of $`T` and no struct
declares the operator, `+` and `+=` take another list of $`T`, and `*` and
`*=` take an `Int`. All four need elements that can be copied. `*` and `*=`
also destroy elements, so a type parameter must have the bound `Deinitable`.
:::

:::readable MojoGrimoire.Parse.comparison? MojoGrimoire.Parse.walked MojoGrimoire.Parse.TyEnv.sequenceComparison
*Rule: comparisons.* Two lists or two arrays of one type are compared by the
operators of their elements, which have to be `Equatable`, and `Comparable` for the
order of arrays. Lists have no order. An untyped literal takes the type of the
other operand. When it stands on the left it is evaluated first, but the operator is
that of the right operand, with the reflected comparison. Another operand of
another type is a `typeMismatch`, also where the elements have no operator. Where the elements are numbers without
fractions, texts or Booleans, no program can tell these steps apart, and the
comparison is that of the values.
:::

:::readable MojoGrimoire.Parse.TyEnv.listMethodCall
*Rule: the methods.* `xs.__add__(ys)`, `xs.__iadd__(ys)`, `xs.__mul__(n)`
and `xs.__imul__(n)` are the operators called by name. `try_index` needs
elements that are `Equatable`. A stop of `None` is as none given.
`deinit_with` takes its list, or its array, with its elements, so the call has to
transfer it or to be made on a new one. `clear` and `shrink` need elements that
are `Deinitable`.
The comparisons can be called by name too, also on an array.
:::

:::readable MojoGrimoire.Parse.TyEnv.listMade
*Rule: a list made from other elements.* `List[T](x)` copies the elements of $`x`. An iterator that
a variable could hold is walked instead, and gives its elements.
:::

```pins
MojoGrimoire.Parse.TyEnv.listMade 10000000


MojoGrimoire.Parse.TyEnv.listMethodCall 8543010966622953666

MojoGrimoire.Parse.TypedArg 5473650941349002676

MojoGrimoire.Parse.TyEnv.listArgument 10081960020457734987

MojoGrimoire.Parse.innermost 9730581366507969571

MojoGrimoire.Parse.TyEnv.listFunction 9189389649239117289

MojoGrimoire.Parse.TyEnv.listOperation 11518089117560115824

MojoGrimoire.Parse.comparison? 5783590363698943901

MojoGrimoire.Parse.walked 6641147812838542841

MojoGrimoire.Parse.TyEnv.sequenceComparison 7253664928850267295
```
