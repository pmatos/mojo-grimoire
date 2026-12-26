import VersoManual
import MojoGrimoire.Parse.InferElements
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Taking a sequence apart: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.lengthError MojoGrimoire.Parse.lengthName MojoGrimoire.Parse.TyEnv.testLength
*Rule: the length of the sequence.* `[a, b] = e` raises the error
`list pattern does not match value length` unless $`e` has two elements, and
`[a, *b] = e` unless it has one or more. The statement needs a place where an
error may go, even when the pattern fits every length. A number is a vector of
one lane, so `[a] = 3` gives `a` the value 3.
:::

:::readable MojoGrimoire.Parse.TyEnv.sequencePart MojoGrimoire.Parse.TyEnv.takeElement
*Rule: the elements.* A value that is a place is read where it is, also when it is
written `x^`, which moves nothing. Any
other value is held until its last element is read. A variable takes a copy of
its element, so the type of the elements must be implicitly copyable. `_` reads
its element and keeps nothing. `*b` is a view of the elements that the other
parts leave, which cannot be changed through $`b`, and no variable declared
before can take it. The variable $`b` itself can be given another view. For a struct
the slice is what its `__getitem__` makes, and `*_` makes it too, and drops it.
The struct is asked for its length once for the test, and once more when the
pattern has a `*`.
:::

:::readable MojoGrimoire.Parse.TyEnv.readElement
*Rule: an element and the place it goes to.* In `[xs[f()], b] = e` the element
is read first, then the index of its place is evaluated, and then the element is
stored. The next element is read after that.
:::

:::readable MojoGrimoire.Parse.loopedName MojoGrimoire.Parse.TyEnv.valuePart
*Rule: a name for what a getter gives.* When the getter of a struct gives a value, that value has no
place, so `ref a` in a pattern for the struct is `escapingReference`. A name in a `for` without `ref` may
stand for such a value.
:::

```pins
MojoGrimoire.Parse.lengthError 9659905167323383814

MojoGrimoire.Parse.TyEnv.testLength 14687777918746295924

MojoGrimoire.Parse.TyEnv.sequencePart 18054272299010739787

MojoGrimoire.Parse.TyEnv.takeElement 12124600152077857360

MojoGrimoire.Parse.TyEnv.readElement 9918226727739387859

MojoGrimoire.Parse.lengthName 1302563409389200453

MojoGrimoire.Parse.loopedName 14122622524489172655

MojoGrimoire.Parse.TyEnv.valuePart 11404239922337558656
```
