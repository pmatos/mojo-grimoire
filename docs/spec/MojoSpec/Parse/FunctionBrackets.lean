import VersoManual
import MojoGrimoire.Parse.FunctionBrackets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.bindBrackets MojoGrimoire.Parse.typedCall MojoGrimoire.Parse.typeParameter? MojoGrimoire.Parse.hasBrackets
*Rule: a type in the brackets of a function.* `min`, `max`, `abs`, `divmod`, `swap`, `repr`
and `len` have a parameter `T`, the type of their arguments, and `any` and `all` one that is
named `IterableType`. A call gives it by its place or by its name:

```
def main():
    print(max[Int](3, 4), min[T=Float64](1, 2.5))
```

This prints `4 1.0`: the arguments convert to the type. Empty brackets say nothing. A
name in the brackets that nothing declares is an `unknownVariable`.
:::

:::readable MojoGrimoire.Parse.misfitBrackets MojoGrimoire.Parse.singleFunctions
*Rule: brackets that do not fit.* More arguments than parameters, or a name that is no
parameter, are the error itself for a function with one declaration, and `noMatchingInit`
for one with several.
:::

```pins
MojoGrimoire.Parse.bindBrackets 14782872015094169524

MojoGrimoire.Parse.typedCall 1054156574152342524

MojoGrimoire.Parse.typeParameter? 4379437550101518158

MojoGrimoire.Parse.hasBrackets 1896060154752901335

MojoGrimoire.Parse.misfitBrackets 3026032400336473112

MojoGrimoire.Parse.singleFunctions 1607173945038045116
```
