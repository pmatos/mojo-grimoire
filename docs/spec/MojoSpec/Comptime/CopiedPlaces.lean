import VersoManual
import MojoGrimoire.Comptime.CopiedPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Copies in generic code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.isBounded MojoGrimoire.Comptime.noteCopied MojoGrimoire.Comptime.noteDeclared MojoGrimoire.Comptime.noteOwn
*Rule: generic code copies where plain code moves.* A variable or parameter, a field
of `self` or a result whose type is a type parameter, or a member of one, is copied
at its last use and dies then. Only `^` moves it. In

```
def keep[T: ImplicitlyCopyable & Deinitable](value: T):
    var a = value
    var b = a
    print("kept")
```

`b` is a copy of `a`, although `a` is not used again, and both copies are made and
destroyed although nothing reads `b`. The type that the code declares counts, not
the one that a call gives: with `W` in the place of `T`, `b` would take the value of
`a`. A value of a struct with parameters, such as `Box[T]`, moves too.
:::

:::readable MojoGrimoire.Comptime.copiesBounded
*Rule: a copy that stands alone.* In generic code the statement `T(copy=value)` makes a
copy, which dies at once. For a type that the code knows, as in `W(copy=value)`, the same
statement makes nothing.
:::

```pins

MojoGrimoire.Comptime.isBounded 13139968264306577487

MojoGrimoire.Comptime.noteCopied 12152050438915638837

MojoGrimoire.Comptime.noteDeclared 16686509234508281957

MojoGrimoire.Comptime.noteOwn 3269448225420547383

MojoGrimoire.Comptime.copiesBounded 1989135829243815577
```
