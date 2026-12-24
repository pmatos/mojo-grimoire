import VersoManual
import MojoGrimoire.Parse.Loops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Traversals" =>

:::moduleDocs
:::

A `for` loop over a range, a list or an array, in terms of simpler steps.

:::readable MojoGrimoire.Parse.borrowedIterator MojoGrimoire.Parse.iteratorOrigin MojoGrimoire.Parse.ForLoop MojoGrimoire.Parse.ForLoop.located MojoGrimoire.Parse.TyEnv.listLoop MojoGrimoire.Parse.valuePieces MojoGrimoire.Parse.TyEnv.cursorLoop MojoGrimoire.Parse.TyEnv.containerLoop
*Traversal.* The source is evaluated in the enclosing scope.
A range supplies its own cursor. A pointer or a number has none, so a loop over
it is `missingMethod`. A list or an array in a place, or a
reference to one, supplies a borrowed iterator. A transfer, a fresh list or
a fresh array supplies an owned traversal. A list whose elements lack
`Deinitable` keeps them, and `for var` then needs to copy each.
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
array, counted from the end for `reversed`, which may change where the list or array may, or a range's value as
a variable. A pointer to a loop variable that is a reference points to the
element, and it can only read it unless the loop is `for ref`. The origin of the
element is that of the list, except in `for ref`, where it is that of an element.
A loop over the codepoints or the bytes of a text binds each as a value that may not
change. A loop over a list of views binds each view, also with `for var`.
:::

:::readable MojoGrimoire.Parse.unusedName MojoGrimoire.Parse.lateName MojoGrimoire.Parse.ownElement MojoGrimoire.Parse.TyEnv.elementName MojoGrimoire.Parse.ForLoop.renamed
*Rule: an element that the body does not read itself.* An element that the loop
owns, whose name no statement of the body reads itself, first exists without
a name and then moves into it. When the body never uses the name, or it is
`_`, the element dies there before the body. An element whose name a
statement reads itself has one move less.
:::

```pins
MojoGrimoire.Parse.lateName 3579568100745761326

MojoGrimoire.Parse.TyEnv.elementName 12958200363821423709

MojoGrimoire.Parse.ForLoop.renamed 11860057721906392905

MojoGrimoire.Parse.unusedName 1584506983479029858

MojoGrimoire.Parse.ownElement 14680033700956005208

MojoGrimoire.Parse.borrowedIterator 3000671792148611220

MojoGrimoire.Parse.iteratorOrigin 16972629898858492988

MojoGrimoire.Parse.ForLoop 4846245756239085431

MojoGrimoire.Parse.TyEnv.listLoop 4039051160500404562

MojoGrimoire.Parse.TyEnv.containerLoop 4893929032790591211

MojoGrimoire.Parse.ForLoop.located 18032764039092826848

MojoGrimoire.Parse.valuePieces 5485697036414942653

MojoGrimoire.Parse.TyEnv.cursorLoop 17291338314297586150
```
