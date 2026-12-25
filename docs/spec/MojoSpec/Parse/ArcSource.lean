import VersoManual
import MojoGrimoire.Parse.ArcSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Shared owners" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.sharedCellSource MojoGrimoire.Parse.sharedOwnerSource
*Rule: what every shared owner has.* `ArcPointer(v)` moves `v` to memory of its
own, with the number of its owners beside it. The number is an atomic value, so
owners of one value can be in several threads.

- A copy of an owner is one more owner of the same value. The value is not
  copied.
- An owner that ends takes one off the number. The last one destroys the value
  and then gives the memory back.
- `a[]` is the place of the value. It can be changed through every owner, even
  one that is only read.
- `a.count()` is the number of owners, `a.ptr()` a pointer to the value that
  only reads, and `a is b` is true when both own the same value.

A value that owns itself through its fields is never destroyed.
:::

:::readable MojoGrimoire.Parse.equalOwnerSource MojoGrimoire.Parse.hashedOwnerSource MojoGrimoire.Parse.writtenOwnerSource
*Rule: what depends on the value.* Two owners are equal when their values are,
the hash of an owner is that of its value, and an owner is written as its value.
Each needs a value that can do the same.
:::

:::readable MojoGrimoire.Parse.sharedCellDecl MojoGrimoire.Parse.sharedOwnerDecl
*Definition: the types.* `ArcPointer[T]` is a struct that is copied implicitly,
whatever $`T` is. A second struct, which has no name in a program, holds the
number of owners and the value.
:::

:::readable MojoGrimoire.Parse.sharedConversion
*Rule: the type of an owner.* `ArcPointer(x)` owns a value of the type that $`x`
has on its own, so `ArcPointer(1)` is an `ArcPointer[Int]`. With more arguments
or none the error is `noMatchingInit`. `OwnedPointer(x)` has the same rule. It copies the value of
a place $`x` whose type needs `.copy()`, where `ArcPointer(x)` is an `implicitCopy`.
:::

```pins
MojoGrimoire.Parse.sharedCellSource 14372437889484794319

MojoGrimoire.Parse.sharedOwnerSource 17406806758905977046

MojoGrimoire.Parse.equalOwnerSource 18111904885928778961

MojoGrimoire.Parse.hashedOwnerSource 18048972907618757821

MojoGrimoire.Parse.writtenOwnerSource 5246422392613452810

MojoGrimoire.Parse.sharedCellDecl 17636787846458538140

MojoGrimoire.Parse.sharedOwnerDecl 15198409053224564780

MojoGrimoire.Parse.sharedConversion 14496374483025582537
```
