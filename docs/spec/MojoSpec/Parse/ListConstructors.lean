import VersoManual
import MojoGrimoire.Parse.ListConstructors
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The constructors of a list by keyword" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.newList
*Rule: which constructor a call runs.* A call `List[T](…)` that gives an
argument by keyword gives all of them so, and their names choose the
constructor.

- `length` and `fill` stand together. `T` must be copyable, `length` an
  `Int`, and `fill` a $`T` or a value that converts to it. When no type is
  written, `T` is the type that a variable holding `fill` has.
- `capacity` stands alone, with `T` written, and is an `Int`.
- `copy=xs` copies a list of $`T`, and takes the list itself when it is no
  place. `move=xs^` takes the list.

The arguments are evaluated in the order of the text. A call that fits
none of these is `noMatchingInit`, once its arguments are typed.
:::

:::readable MojoGrimoire.Parse.arrayKeywords MojoGrimoire.Parse.hasDefault MojoGrimoire.Parse.filledArray
*Rule: the constructors of an array.* In `Array[T, n](fill=v)`, `T` must be copyable, and `v` a $`T` or a
value that converts to it. `Array[T, n]()` needs a `T` that `T()` makes, and
`Array[T, n](fill_with=f)` a function from `Int` to `T`. The elements stand in no
call of their own, so `Array[Int, 2](1, 2)` is `noMatchingInit`. The type is always written. A name that no
constructor of an array has is `noMatchingInit`, and the names of its other
constructors are outside the subset.
:::

:::readable MojoGrimoire.Parse.bindNewList
*Definition: which calls these are.* A call of `List`, with its type written
or not, is one of these unless the program gives the name `List` to
something of its own.
:::

```pins
MojoGrimoire.Parse.TyEnv.newList 7559205915374101081

MojoGrimoire.Parse.arrayKeywords 14005794219305241800

MojoGrimoire.Parse.filledArray 16452021696528793040

MojoGrimoire.Parse.bindNewList 16573575179141668755

MojoGrimoire.Parse.hasDefault 9371755480997484217
```
