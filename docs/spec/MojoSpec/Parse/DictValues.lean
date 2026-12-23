import VersoManual
import MojoGrimoire.Parse.DictValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Dictionary literals" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.dictTypes? MojoGrimoire.Parse.TyEnv.fitAll MojoGrimoire.Parse.dictLiteral
*Rule: the type of a dictionary literal.* Where a type of dictionaries is
expected, each key and each value takes its type from it. Where none is
expected, the first pair alone gives the types, each as a variable declared
with that value has. A key or a value that does not fit, a type that
cannot be that of a key, and one that cannot be copied leave the literal
without a type, which is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.emptyBraces MojoGrimoire.Parse.bracesValue
*Rule: empty braces.* `{}` where a type is expected is a call of that type
without arguments: an empty dictionary, a zero, or a value of a struct of the program.
Where none is expected it has no type, as `[]` has none. `{length = n}` is a
`Layout` where one is expected.
:::

:::readable MojoGrimoire.Parse.appliedCreation
*Rule: what a construction expects.* The arguments of $`T(e_1, \ldots, e_n)` are
expected to have the types of the elements when $`T` is a type of tuples, the
type of what is held when it is an `Optional`, and the types of the
initializer's parameters when it is a type of dictionaries.
:::

```pins

MojoGrimoire.Parse.dictTypes? 12027233280921246451

MojoGrimoire.Parse.TyEnv.fitAll 4845810405432703965

MojoGrimoire.Parse.dictLiteral 1434656406706178311

MojoGrimoire.Parse.emptyBraces 18069432371450611019

MojoGrimoire.Parse.bracesValue 319111188665564371

MojoGrimoire.Parse.appliedCreation 13951692061674666804
```
