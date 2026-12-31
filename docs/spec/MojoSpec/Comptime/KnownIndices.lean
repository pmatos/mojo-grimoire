import VersoManual
import MojoGrimoire.Comptime.KnownIndices
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operations in the place of a known call: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Comptime.indexNumber MojoGrimoire.Comptime.knownOperation MojoGrimoire.Comptime.knownMlir?
*Rule: operations in functions with `@always_inline("builtin")`.* A call of such a function on arguments that are known is
replaced by its value everywhere, in a type too. A sum, a difference and a product
of indices are those of their numbers, so when `f(n)` returns `index.add` of `n` and `n`, `P[f(n)]` and
`P[n + n]` are one type. An operation without a result is an error only where its value is used.
One on constants that the function itself writes is the constant that it is anywhere, if it is one.
:::

```pins
MojoGrimoire.Comptime.indexNumber 12738895303258948574

MojoGrimoire.Comptime.knownOperation 10643647338639080321

MojoGrimoire.Comptime.knownMlir? 8604051654074919722
```
