import VersoManual
import MojoGrimoire.Comptime.LibraryBrackets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values in the brackets of library functions: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.libraryBrackets
*Definition: what the brackets take.* The functions of `std.bit` that turn bits have one
parameter, `shift: Int`. `prefetch` has one, `params: PrefetchOptions`. The other
functions of `std.bit` have two that the argument decides, `dtype` and `width`, and only
their names can give them.
:::

:::readable MojoGrimoire.Comptime.bracketCall? MojoGrimoire.Comptime.countOf? MojoGrimoire.Comptime.advisesWriting
*Rule: a call with values in brackets.* The value is known at compile time. It can be a
literal, a constant, a parameter or a call:

```
from std.bit import rotate_bits_left

def turned[k: Int](x: Int) -> Int:
    return rotate_bits_left[k + 1](x)
```

A variable there is `valueAsType`, a value of another type `typeMismatch`, two values
or none `arityMismatch`, and another name `unexpectedKeyword`.

In `count_leading_zeros[dtype=d](x)` the type of $`x` has to have the lanes $`d`, and $`x` cannot be
an integer literal: `typeMismatch`. `prefetch[o](p)` does nothing here. When $`o` says that the
program will write, a pointer $`p` that only reads is a `violatedConstraint`.
:::

```pins

MojoGrimoire.Comptime.libraryBrackets 15112340572829634061

MojoGrimoire.Comptime.bracketCall? 1478279745262324322

MojoGrimoire.Comptime.countOf? 15427391772231717276

MojoGrimoire.Comptime.advisesWriting 12331002630477371316
```
