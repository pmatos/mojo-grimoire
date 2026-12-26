import VersoManual
import MojoGrimoire.Parse.Vectorize
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of vectorize" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.vectorizeLines
*Rule: the groups of `vectorize`.* `vectorize[W](n, f)` calls `f[W](i)` for
$`i = 0, W, 2W, \ldots` while a whole group fits, and then `f[1](i)` for each index
that is left. $`W` must be at least 1.

```
from std.algorithm import vectorize

def main():
    def f[width: Int](i: Int):
        print(width, i)
    vectorize[4](9, f)
```

This program calls `f[4](0)`, `f[4](4)` and `f[1](8)`.

- With the size in the brackets, `vectorize[W, size=n](f)`, a rest $`r` that is
  a power of two is one call `f[r](n - r)`.
- A function of two arguments gets the number of indices to handle as the
  second. Its width is always $`W`, and the rest is one call.
- `unroll_factor=U` changes no call when the size is not negative. $`U` must be at least 1.
- For a negative size, let $`\mathit{down}(n, k) = n - ((n \bmod 2^{64}) \bmod k)`.
  The calls of width $`W` are those for the indices from 0 below
  $`\mathit{down}(n, W U)` and from there below $`\mathit{down}(n, W)`. Those
  of width 1 go from there to $`n`. A negative size in the brackets is an
  error.
:::

:::readable MojoGrimoire.Parse.groupArity MojoGrimoire.Parse.headerArity MojoGrimoire.Parse.misfitsVectorize
*Rule: the function.* It has one parameter in brackets and one or two arguments,
all of the type `Int`, and it neither raises nor gives a result. Their names
do not matter. The arguments of `vectorize` have the names `size` and
`closure`, and $`W` has none. What stands in the brackets is known when the program is
compiled, and the size is an `Int`. Any other call is a `noMatchingInit`. A `lambda` is a
function that is declared just before the call and reads what it captures.
:::

:::readable MojoGrimoire.Parse.vectorizeTokens MojoGrimoire.Parse.withoutVectorize MojoGrimoire.Parse.vectorizeCall
*Definition: where a call stands.* A call of `vectorize` is a statement, also after `;`, after the `:` of
`if c:` on its line, and as `_ = vectorize[W](n, f)`. The size is evaluated once, before the first group.
:::

:::readable MojoGrimoire.Parse.argumentParts MojoGrimoire.Parse.partName
*Definition: the arguments of a call.* A comma inside brackets is part of an
argument.
:::

```pins
MojoGrimoire.Parse.headerArity 9574178646116852992

MojoGrimoire.Parse.vectorizeLines 18045063195397135473

MojoGrimoire.Parse.groupArity 17575498415564238391

MojoGrimoire.Parse.misfitsVectorize 17396618166431255586

MojoGrimoire.Parse.vectorizeTokens 10375157437137438923

MojoGrimoire.Parse.withoutVectorize 7674166858004901675

MojoGrimoire.Parse.vectorizeCall 4063410808499239180

MojoGrimoire.Parse.argumentParts 10142317596882666851

MojoGrimoire.Parse.partName 7500670855754542604
```
