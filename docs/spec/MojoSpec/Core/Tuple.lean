import VersoManual
import MojoGrimoire.Core.Tuple
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of tuples" =>

:::moduleDocs
:::

A tuple is a value of a fixed number of elements, each with a type of its
own.

:::readable MojoGrimoire.Core.appliedMark MojoGrimoire.Core.appliedTy MojoGrimoire.Core.appliedGeneric? MojoGrimoire.Core.tupleOfTypes
*Definition: an applied type.* `Tuple[A, B]` applies `Tuple` to the types
$`A` and $`B`. Until each argument is known to be a type, the application
keeps its arguments as they are written. `(A, B)`, in a place for a type,
is a tuple whose elements are types. It is a value, and no type.
:::

:::readable MojoGrimoire.Core.tupleName MojoGrimoire.Core.isTupleName MojoGrimoire.Core.isTupleTy
*Definition: a type of tuples.* `Tuple[A, B]` is a type like that of a
struct, and its name is its text. Two such types are equal when their
elements have the same types in the same order. `Tuple[]` is the type of
the empty tuple.
:::

:::readable MojoGrimoire.Core.tupleIndex? MojoGrimoire.Core.isElementField
*Definition: the elements of a tuple.* The element $`t[K]` is the field of
$`t` named by the number $`K`. So two different elements are two different
places, as two fields of a struct are, and an element is a part of its
tuple.
:::

:::readable MojoGrimoire.Core.tupleCall MojoGrimoire.Core.noneCall
*Definition: a tuple literal.* $`(e_1, \ldots, e_n)` makes a tuple of its
elements. Before the types of the elements are known, so is the literal's
a call of a constructor without a type. An element may be `None`, the
only value of its type.
:::

```pins
MojoGrimoire.Core.appliedMark 14917127540531726848

MojoGrimoire.Core.appliedTy 4055071981551578118

MojoGrimoire.Core.appliedGeneric? 7144577035114239060

MojoGrimoire.Core.tupleOfTypes 18214953601172330295

MojoGrimoire.Core.tupleName 12485679270140309111

MojoGrimoire.Core.isTupleName 12236237542636326581

MojoGrimoire.Core.isTupleTy 7608275270594514955

MojoGrimoire.Core.tupleIndex? 1318357213855765845

MojoGrimoire.Core.isElementField 13802142795872730107

MojoGrimoire.Core.tupleCall 17913690543410960165

MojoGrimoire.Core.noneCall 6401400342652722591
```
