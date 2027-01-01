import VersoManual
import MojoGrimoire.Parse.DequeTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring the types of deques, linked lists, heaps and bit sets" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.destroyingDequeMethods MojoGrimoire.Parse.sequenceDecl MojoGrimoire.Parse.dequeDecl MojoGrimoire.Parse.linkedListDecl
*Definition: the declarations of `Deque[T]` and `LinkedList[T]`.* Each has the
members that the sections above give to every value of the type, and those that copy, compare or
write the elements only when they can be copied, compared or written, for which a trait that only an extension gives does not count. Neither is copied implicitly.
A deque whose elements must be destroyed by a call has no method that adds, removes or destroys elements but
`pop` and `popleft`, and such a linked list has all but `clear`.
:::

:::readable MojoGrimoire.Parse.heapDecl MojoGrimoire.Parse.bitSetDecl
*Definition: the declarations of `BinaryHeap[T]` and `BitSet[n]`.* The elements
of a heap have an order and can be copied. Neither type is copied implicitly, and a heap is not written.
:::

```pins

MojoGrimoire.Parse.sequenceDecl 13453758532136996057

MojoGrimoire.Parse.dequeDecl 371433215615160415

MojoGrimoire.Parse.linkedListDecl 5302040501488373850

MojoGrimoire.Parse.heapDecl 17194936799553553090

MojoGrimoire.Parse.bitSetDecl 13338590075703622081

MojoGrimoire.Parse.destroyingDequeMethods 6235028670590468561
```
