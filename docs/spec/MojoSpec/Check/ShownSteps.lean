import VersoManual
import MojoGrimoire.Check.ShownSteps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a view shows: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.viewSteps MojoGrimoire.Check.ownedSteps MojoGrimoire.Check.shownSteps MojoGrimoire.Check.argSteps MojoGrimoire.Check.viewShapes
*Definition: what a view shows.* A view of a list shows the elements of the
list, and one of an array the array itself, whose elements it holds in
place. A view of a view shows what that view shows. A view that a call gives
shows elements of a part of its origins that only the callee knows. So a
change of the length of a list ends each view of it, as it ends a reference
to an element.

A view in a field of a struct shows what its origin names. A view of a text shows
the bytes of the text. They are to a `String` what the elements
are to a list, so a call that may change the text invalidates the view.

What an `OwnedPointer` $`o` owns is an element of $`o`. Another value in $`o`, or a call
that takes $`o` `mut`, invalidates a reference to it, and `o[] = v` does not.
:::

:::readable MojoGrimoire.Check.showsSame
*Rule: two lists of views.* The origin of the text that the views show is a part of the type of the list. So
`s.split() == t.split()` compares two types, `typeMismatch`, and `s.split() == s.split(",")` compares two lists.
:::

```pins

MojoGrimoire.Check.viewSteps 3142555410809283974

MojoGrimoire.Check.shownSteps 18350251762259328326


MojoGrimoire.Check.argSteps 1242533557771711581

MojoGrimoire.Check.viewShapes 116971273479771289

MojoGrimoire.Check.ownedSteps 11706678602803103945

MojoGrimoire.Check.showsSame 7428738227964939052
```
