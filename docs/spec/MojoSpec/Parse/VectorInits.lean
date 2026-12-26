import VersoManual
import MojoGrimoire.Parse.VectorInits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Numbers and vectors in braces" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.bracedNumber MojoGrimoire.Parse.TyEnv.braced
*Rule: braces where a number is expected.* Where the type $`T` of a number, of a
vector, $`\mathsf{Bool}`, $`\mathsf{String}` or $`\mathsf{Error}` is expected, `{a, b}` is the call
$`T(a, b)`. So `{}` is a zero, an empty text or a vector of zeros, `{x}` converts
$`x`, the error `{1, 2}` has the text `12`, and what does not fit is the error of the call. In `v + {1, 2}` the type of
the vector `v` is expected.
:::

:::readable MojoGrimoire.Parse.TyEnv.bracedLibrary
*Rule: braces where a type of the library is expected.* `{…}` is the call of that type with the same arguments:

```
var d: Deque[Int] = {1, 2}        # Deque[Int](1, 2)
var c: Counter[String] = {}       # Counter[String]()
var t: StaticTuple[Int, 3] = {7}  # StaticTuple[Int, 3](7), three times 7
```

What none of its initializers takes is `noMatchingInit`, and a `typeMismatch` where the braces are an argument.
Lists, sets, dictionaries, tuples, optional values and variants have rules of their own.
:::

```pins
MojoGrimoire.Parse.TyEnv.bracedNumber 3076651643389762350

MojoGrimoire.Parse.TyEnv.bracedLibrary 4008139600591255785

MojoGrimoire.Parse.TyEnv.braced 12974003898723748968
```
