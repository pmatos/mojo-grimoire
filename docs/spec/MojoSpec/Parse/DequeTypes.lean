import VersoManual
import MojoGrimoire.Parse.DequeTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring the types of deques, linked lists, heaps and bit sets" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.sequenceDecl MojoGrimoire.Parse.dequeDecl MojoGrimoire.Parse.linkedListDecl
*Definition: the declarations of `Deque[T]` and `LinkedList[T]`.* Each has the
members that the sections above give to every value of the type, and those that copy, compare or
write the elements only when they can be copied, compared or written. Neither is copied implicitly.
:::

:::readable MojoGrimoire.Parse.heapDecl MojoGrimoire.Parse.bitSetDecl
*Definition: the declarations of `BinaryHeap[T]` and `BitSet[n]`.* The elements
of a heap have an order and can be copied. Neither type is copied implicitly, and a heap is not written.
:::

```pins

MojoGrimoire.Parse.sequenceDecl 11472070365112872290

MojoGrimoire.Parse.dequeDecl 994795695400470441

MojoGrimoire.Parse.linkedListDecl 4097025420945047351

MojoGrimoire.Parse.heapDecl 17194936799553553090

MojoGrimoire.Parse.bitSetDecl 13338590075703622081
```
