import VersoManual
import MojoGrimoire.Check.RangeMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of a range" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.rangeMethodBuilder MojoGrimoire.Check.boundRangeMethod MojoGrimoire.Check.rangeMethod
*Range methods.* The methods `copy` and `__iter__` each return a copy of the range.
The method `__len__` reads the range, takes no other arguments and
returns an `Int` regardless of the element type.
The method `__next__` takes a mutable receiver and no other arguments.
Its result has the scalar type of the range. The method `__getitem__`
reads the range and an `Int` index and gives a value of that same scalar type.
A call of `__init__` takes the bounds of the receiver's form, with an
optional `idx` for the
strided form, and returns a new range. The result of `__deinit__`
is `None`.
:::

```pins

MojoGrimoire.Check.boundRangeMethod 10186734423764809593

MojoGrimoire.Check.rangeMethod 15859336576579010222

MojoGrimoire.Check.rangeMethodBuilder 11554001467787138864
```
