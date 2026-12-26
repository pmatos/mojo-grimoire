import VersoManual
import MojoGrimoire.Core.StaticTuple
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of static tuples" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.isStaticTupleName MojoGrimoire.Core.typeNumber? MojoGrimoire.Core.staticTupleName
*Definition: a type of static tuples.* `StaticTuple[T, n]` is a type like that
of a struct, named by its text: that of its elements, then their number, which
is part of the type. Two types with different numbers are different types.
:::

:::readable MojoGrimoire.Core.isIndexListName MojoGrimoire.Core.indexListName MojoGrimoire.Core.indexType?
*Definition: a type of lists of indices.* `IndexList[n]` is a static tuple of
$`n` values of the type `Int` that has operators. It is a type of its own.
`IndexList[n, element_type=t]` is another one for each type $`t` of numbers, which
decides how a number is stored. Without it the type is `DType.int64`, and naming
this one gives the same type.
:::

:::readable MojoGrimoire.Core.asIndexCall
*Definition: an argument of `Index`.* `Index(a, b)` makes an `Int` of each
argument, as `Int(a)` does. Until its type is known, each is a call.
:::

:::readable MojoGrimoire.Core.isStaticMethod
*Definition: the method with an index in brackets.* `t.get[1]()` stands for one
method for each index.
:::

```pins

MojoGrimoire.Core.isStaticTupleName 4855915882360309859

MojoGrimoire.Core.typeNumber? 4989425978616856127

MojoGrimoire.Core.staticTupleName 15407623872065722341

MojoGrimoire.Core.isIndexListName 9994966974743436347

MojoGrimoire.Core.indexListName 16996054827927502928

MojoGrimoire.Core.isStaticMethod 8202712843410553056

MojoGrimoire.Core.indexType? 10014882763882055738

MojoGrimoire.Core.asIndexCall 12073265341111684689
```
