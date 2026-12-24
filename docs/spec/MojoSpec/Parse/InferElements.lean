import VersoManual
import MojoGrimoire.Parse.InferElements
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Taking a sequence apart: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.lengthError MojoGrimoire.Parse.takenElement? MojoGrimoire.Parse.TyEnv.testLength
*Rule: the length of the sequence.* `[a, b] = e` raises the error
`list pattern does not match value length` unless $`e` has two elements, and
`[a, *b] = e` unless it has one or more. The statement needs a place where an
error may go, even when the pattern fits every length. A number is a vector of
one lane, so `[a] = 3` gives `a` the value 3.
:::

:::readable MojoGrimoire.Parse.TyEnv.sequencePart MojoGrimoire.Parse.TyEnv.takeElement
*Rule: the elements.* A value that is a place is read where it is, and any
other value is held until its last element is read. A variable takes a copy of
its element, so the type of the elements must be implicitly copyable. `_` reads
its element and keeps nothing. `*b` is a view of the elements that the other
parts leave, which cannot be changed through $`b`, and no variable declared
before can take it.
:::

:::readable MojoGrimoire.Parse.TyEnv.readElement
*Rule: an element and the place it goes to.* In `[xs[f()], b] = e` the element
is read first, then the index of its place is evaluated, and then the element is
stored. The next element is read after that.
:::

```pins

MojoGrimoire.Parse.lengthError 9659905167323383814

MojoGrimoire.Parse.takenElement? 4677197538103062531

MojoGrimoire.Parse.TyEnv.testLength 15869950361330478759

MojoGrimoire.Parse.TyEnv.sequencePart 13832284728570390261

MojoGrimoire.Parse.TyEnv.takeElement 10592676000487983950

MojoGrimoire.Parse.TyEnv.readElement 9918226727739387859
```
