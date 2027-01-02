import VersoManual
import MojoGrimoire.Parse.TypeCounts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.TypeCounts` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "How many arguments a type has in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.dropEmptyBrackets
*Rule: empty brackets.* `X[](…)` is `X(…)` for a generic type of the library, so the
arguments give the parameters:

```
def main():
    print(List[]([1, 2]))
```

This prints `[1, 2]`. The brackets after `Tuple` say that it has no elements.
:::

:::readable MojoGrimoire.Parse.typeCounts? MojoGrimoire.Parse.extendedTerm MojoGrimoire.Parse.countedTerm MojoGrimoire.Parse.countedArray? MojoGrimoire.Parse.listTerm MojoGrimoire.Parse.unboundCallee
*Rule: a call with another number of parameters.* `List` and `Optional` take one
type, `Dict` two, and `Array` a type and a size. A call that gives fewer of them in brackets,
such as `Array[Int](1, 2)`, fits no initializer, `noMatchingInit`, even where the
arguments would tell the others. So does the name alone when the arguments do not tell the
parameters: `Optional()`, `Dict()`, and `Set()` where the file imports it. More of them, as in `List[Int, Int](1)`, are
`arityMismatch`, and an error in the arguments of the call comes after that.
:::

:::readable MojoGrimoire.Parse.emptyBracketsCall
*Rule: empty brackets on a name without parameters.* They give a function of the
library nothing, so `len[](xs)` is `len(xs)`. A type without parameters takes none,
not even an empty list of them: `Int[](1)` is `arityMismatch`, as `Int[0](1)` is.
:::

```pins
MojoGrimoire.Parse.dropEmptyBrackets 12529239736556758765

MojoGrimoire.Parse.typeCounts? 7951600429152990271

MojoGrimoire.Parse.countedTerm 15870383986499701487

MojoGrimoire.Parse.countedArray? 3253208197688270053

MojoGrimoire.Parse.listTerm 17645636323756879228

MojoGrimoire.Parse.unboundCallee 10619649295459565892

MojoGrimoire.Parse.emptyBracketsCall 17058793970279199601

MojoGrimoire.Parse.extendedTerm 7803137905594977547

```
