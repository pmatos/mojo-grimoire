import VersoManual
import MojoGrimoire.Parse.LinkedListSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of linked lists" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.linkedListSource
*Rule: in and out.* An element of a linked list stays where it is until it is
taken out, so nothing that happens to the others moves it.

- `append(x)`, `prepend(x)` and `insert(i, x)` add an element, `pop()` and `pop(i)`
  give the last and the one at $`i`, and `maybe_pop` does the same as an
  optional value.
- `d.get_nth(i)` is a reference to an element. There is no `d[i]`.
- An index counts from the front. One that is negative or past the elements
  stops the program with `indexOutOfBounds`.
- `pop()` raises on an empty list, and `maybe_pop()` gives `None`.
- `d.extend(e^)` takes the elements out of another linked list, and `reverse`
  turns the order around.
:::

:::readable MojoGrimoire.Parse.copiedLinkedListSource
*Rule: copying.* A copy copies each element and then moves it to its place.
:::

:::readable MojoGrimoire.Parse.equalLinkedListSource MojoGrimoire.Parse.writtenLinkedListSource
*Rule: comparing and writing.* `==`, `in`, `count` and `index` compare from the
front, and `index` raises when no element is equal. A linked list is written as a list is.
:::

```pins

MojoGrimoire.Parse.linkedListSource 16827073543561823514

MojoGrimoire.Parse.copiedLinkedListSource 6643992311201423008

MojoGrimoire.Parse.equalLinkedListSource 15209707613846856

MojoGrimoire.Parse.writtenLinkedListSource 11011773089844500883
```
