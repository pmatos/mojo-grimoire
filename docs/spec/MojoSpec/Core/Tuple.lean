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
elements have the same types in the same order, with the same origins. `Tuple[]` is the type of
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

:::readable MojoGrimoire.Core.unpackName MojoGrimoire.Core.sequenceName MojoGrimoire.Core.isHeldSequence MojoGrimoire.Core.nestedName MojoGrimoire.Core.isUnpacked MojoGrimoire.Core.ownedUnpack MojoGrimoire.Core.movesApart
*Definition: a tuple taken apart.* `var a, b = e`, `a, b = e` and
`for a, b in xs` hold the tuple in a hidden variable. When it is a value of
its own, its elements move out of it one by one, each a part of its own as a field of a struct is, and the variable ends with those that are left. So
do the parts of a value that a case of a `match` takes apart. `[a, *b] = e` holds
the sequence in a hidden variable in the same way, and its elements stay in it.
:::

:::readable MojoGrimoire.Core.losesParts
*Definition: values that may end in part.* A tuple may, and so may an entry of a dictionary that ends by a call: a closure that
takes only the key over leaves the value, which dies after the call.
:::

:::readable MojoGrimoire.Core.takenMark MojoGrimoire.Core.takenWhole MojoGrimoire.Core.takenName MojoGrimoire.Core.isTakenWhole
*Definition: a value that a case takes apart.* The value stands in a hidden
variable, to which it did not move, since it is the same value under another
name. Each part that no name of the pattern stands for moves to a hidden
variable of its own.
:::

:::readable MojoGrimoire.Core.unraisedName
*Definition: an error that may not be raised.* A `for` whose pattern tests a length may raise an error. Where the
function may raise none, that is told once the rest of the function is right.
:::

```pins
MojoGrimoire.Core.appliedMark 9197304342280347124

MojoGrimoire.Core.appliedTy 16181879782254019467

MojoGrimoire.Core.appliedGeneric? 10003937015358300817

MojoGrimoire.Core.tupleOfTypes 17860348157884729970

MojoGrimoire.Core.tupleName 9175518025401473589

MojoGrimoire.Core.isTupleName 510021590527845314

MojoGrimoire.Core.isTupleTy 6653099017909906342

MojoGrimoire.Core.tupleIndex? 9803597640534868244

MojoGrimoire.Core.isElementField 13293999092565906184

MojoGrimoire.Core.tupleCall 18063684394650249088

MojoGrimoire.Core.noneCall 14749564507355009484

MojoGrimoire.Core.unpackName 5028587282183474092

MojoGrimoire.Core.isUnpacked 10752636523120787783

MojoGrimoire.Core.ownedUnpack 2043224306037202270

MojoGrimoire.Core.movesApart 5163541155338508541

MojoGrimoire.Core.takenMark 6018479414750180505

MojoGrimoire.Core.takenWhole 13735830036691417655

MojoGrimoire.Core.takenName 11857506510593078539

MojoGrimoire.Core.isTakenWhole 13377126732778433271

MojoGrimoire.Core.sequenceName 7798263401632031660

MojoGrimoire.Core.isHeldSequence 15040219940942788433

MojoGrimoire.Core.nestedName 7563225151889119389

MojoGrimoire.Core.unraisedName 14747737510847503891

MojoGrimoire.Core.losesParts 11878370348574755447
```
