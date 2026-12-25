import VersoManual
import MojoGrimoire.Parse.GenericCopies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What an instance copies: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Stmt.declared MojoGrimoire.Parse.Stmt.blockDeclared MojoGrimoire.Parse.boundedPlaces MojoGrimoire.Parse.withGenericCopies
*Rule: which variables an instance copies.* A parameter, a variable or the result
of a generic function is copied at its last use, never moved, when the function
declares it with a type parameter as its type. In

```
def both[T: ImplicitlyCopyable & Deinitable](value: T, plain: W):
    var a = value
    var b = a
    var c = plain
    var d = c
```

`b` is a copy of `a` in every instance, `both[W]` too, and `d` takes the value of
`c`. A variable of an inner block counts in the same way.
:::

```pins

MojoGrimoire.Parse.Stmt.declared 194212250068741888

MojoGrimoire.Parse.Stmt.blockDeclared 3170586186819643037

MojoGrimoire.Parse.boundedPlaces 15744138899561314200

MojoGrimoire.Parse.withGenericCopies 18242264600327443616
```
