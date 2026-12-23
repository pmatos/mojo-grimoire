import VersoManual
import MojoGrimoire.Parse.Loops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Traversals" =>

:::moduleDocs
:::

A `for` loop over a range, a list or an array, in terms of simpler steps.

:::readable MojoGrimoire.Parse.borrowedIterator MojoGrimoire.Parse.iteratorOrigin MojoGrimoire.Parse.ForLoop MojoGrimoire.Parse.ForLoop.located MojoGrimoire.Parse.TyEnv.listLoop MojoGrimoire.Parse.TyEnv.forLoop
*Traversal.* The source is evaluated in the enclosing scope.
A range supplies its own cursor. A list or an array in a place, or a
reference to one, supplies a borrowed iterator. A transfer, a fresh list or
a fresh array supplies an owned traversal.
Each borrowed traversal starts with its own cursor over the length.
It binds a read-only reference at each position, in order from the
chosen end. A change to the element through the list is visible through
that reference. A consuming traversal instead takes the first remaining
element into a fresh slot. Its remaining elements live until the last
use of the traversal. An empty list skips the body. Advancing precedes
the body, so that `continue` reaches the next element.
`for var` binds instead a variable of its own: a copy of a borrowed
element, or the element or the range's value itself. `for ref` binds a
reference to the element at the cursor's position of a borrowed list or
array, which may change where the list or array may, or a range's value as
a variable. A pointer to a loop variable that is a reference points to the
element, and it can only read it unless the loop is `for ref`.
:::

```pins

MojoGrimoire.Parse.borrowedIterator 3000671792148611220

MojoGrimoire.Parse.iteratorOrigin 16972629898858492988

MojoGrimoire.Parse.ForLoop 4846245756239085431

MojoGrimoire.Parse.TyEnv.listLoop 6907059314219475813

MojoGrimoire.Parse.TyEnv.forLoop 13407879676674208529

MojoGrimoire.Parse.ForLoop.located 18032764039092826848

```
