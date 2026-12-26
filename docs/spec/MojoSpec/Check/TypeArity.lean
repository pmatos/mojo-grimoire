import VersoManual
import MojoGrimoire.Check.TypeArity
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments in brackets of the types of the library" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TypeSlot MojoGrimoire.Check.typeSlots? MojoGrimoire.Check.neededSlots
*Definition: the parameters of a type of the library.* `Dict` takes two types, `Set`,
`Counter`, `Deque`, `LinkedList` and `BinaryHeap` one, `StaticTuple` a type and a number, and `BitSet`
and `IndexList` a number. A dictionary, a set and a counter take one more, which may be left out:
what makes the hashers of the keys. That is a `DefaultHashBuilder`, whose own argument is the type of a hasher.
:::

:::readable MojoGrimoire.Check.lacksArguments
*Rule: too few arguments.* A value of such a type with an argument missing has no
initializer: `Dict[Int]()` is `noMatchingInit`.
:::

```pins
MojoGrimoire.Check.TypeSlot 17243739120054175147

MojoGrimoire.Check.typeSlots? 16334657777691050069

MojoGrimoire.Check.neededSlots 1751577146263226014

MojoGrimoire.Check.lacksArguments 5632883865352525541
```
