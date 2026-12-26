import VersoManual
import MojoGrimoire.Parse.LibraryOrigins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Origins in the types of library functions" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.withParameters MojoGrimoire.Parse.FunDecl.closedOrigins
*Rule: a library function for pointers.* A function of the library that a call instantiates for a type with origins has
an origin parameter for each of them, so its body names no variable of the caller. In the code of a closure the type of
a captured pointer has such parameters too.

```
def show(xs: List[Int]):
    var p = Pointer(to=xs[0])
    var q = Pointer(to=xs[1])
    swap(p, q)
    print(p[], q[])  # 2 1 for [1, 2]
```
:::

```pins
MojoGrimoire.Parse.withParameters 13804129378208248693
MojoGrimoire.Parse.FunDecl.closedOrigins 3094689303889452635
```
