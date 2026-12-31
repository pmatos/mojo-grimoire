import VersoManual
import MojoGrimoire.Comptime.MlirConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Indices while the program is built: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Comptime.pastedText MojoGrimoire.Comptime.joinedConstant
*Rule: constants joined in brackets.* ``__mlir_attr[`-`, k]`` joins texts and constants. A constant $`k` stands there as
the text `3 : index`, and what follows a whole constant means nothing. Nothing but blanks stands
before a parameter in brackets. A constant or a type of another kind than an index is `typeMismatch`.
:::

:::readable MojoGrimoire.Comptime.indexOfNumber MojoGrimoire.Comptime.mlirConstant? MojoGrimoire.Comptime.knownForm?
*Rule: indices that are known.* `n.__mlir_index__()` of a number that is known is an index that is known, and
`Int(mlir_value=i)` of such an index is a number that is known. Each may stand in brackets, in a constant and
in a type. An index is never converted: where another type is expected it is `typeMismatch`. The index of a
vector of several lanes is an error, but only where it is used.
:::

:::readable MojoGrimoire.Comptime.reducedThere MojoGrimoire.Comptime.ofParameter MojoGrimoire.Comptime.ofOpenType MojoGrimoire.Comptime.valueAttribute
*Rule: the attribute `value`.* `index.constant` takes a constant that is known where it is written: a constant of the
program, a sum of constants, a choice between them, or a call of a function with
`@always_inline("builtin")`. A parameter in brackets and the variable of a `comptime for` are not known
there, and neither are a constant of `Self` or of a type parameter, an element of a list, the index of a vector and the
result of any other function.
:::

:::readable MojoGrimoire.Comptime.inlinedCall?
*Rule: a known call as the program runs.* A call of a function with
`@always_inline("builtin")` on arguments that are known is replaced by its value in a function that runs, too.
It counts as a constant there only if an argument is an operation that is one.
:::

:::readable MojoGrimoire.Comptime.indexMember? MojoGrimoire.Comptime.mlirStep
*Rule: an operation is no constant.* Where a constant must stand, in brackets, in a `comptime` or as a default, an
operation is `valueAsType`, whatever its operands are. A function that holds one may be called there.

A type parameter that stands for `__mlir_type.index` has the members that its bounds give it. The type as it is written has none.
The index of a vector that a name stands for is that of a constant.
:::

```pins
MojoGrimoire.Comptime.pastedText 14818305053175427831

MojoGrimoire.Comptime.joinedConstant 272507362232139941

MojoGrimoire.Comptime.indexOfNumber 105114523835228555

MojoGrimoire.Comptime.mlirConstant? 10662485415638380917

MojoGrimoire.Comptime.knownForm? 16942039931865026584

MojoGrimoire.Comptime.reducedThere 12396358388369091578

MojoGrimoire.Comptime.ofParameter 13040570350102487789

MojoGrimoire.Comptime.ofOpenType 11920259316396087287

MojoGrimoire.Comptime.valueAttribute 11809907397204697264

MojoGrimoire.Comptime.inlinedCall? 16099357170982592202

MojoGrimoire.Comptime.indexMember? 2235770340513974881

MojoGrimoire.Comptime.mlirStep 4478214322495569676
```
