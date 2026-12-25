import VersoManual
import MojoGrimoire.Elab.UnreadCopies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Copies and results that nothing reads" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.withoutDrop MojoGrimoire.Elab.copiesItself MojoGrimoire.Elab.outlivesCopy MojoGrimoire.Elab.unmadeCopy
*Rule: a copy that is not made.* A declaration or an assignment copies its
value into a whole variable, or a field, when the value is a place, a call that returns a
reference, or the element that a loop over a borrowed list or array visits.
When the variable or the field dies right after it, and is not the place that it copies,
no copy is made: no copy initializer
runs, and no destructor for what it would fill. A field dies there when it is
assigned again before anything reads it. The rule is the same where the
destruction first checks whether the variable still has a value, as after an
assignment whose call may raise. A copy that copies the bits of a
type that is not register-passable is made all the same, and so are the copy of a
value of a type parameter (`ofTypeParameter`) and the copy of
the target of a pointer into the variable that the pointer may point to. So is
a copy through a reference that may refer to the old value of what it fills
(`outlivesCopy`): `a = same(a)` copies $`a` though nothing reads it later. A variable
that is given `T(copy=x)` and never read gets no value, and $`x` is neither copied nor moved.

*Rule: a result that is not read.* A call that returns no reference and
cannot raise itself builds its result in the new variable that it
initializes. When the variable dies right after its declaration, the result
dies as the call ends, before the temporaries that the call borrowed. An
assignment, a call that may raise and a literal that holds the result end
their temporaries first.
:::

:::readable MojoGrimoire.Elab.buildsResult
*Definition: a call that builds its result in place.* It is a call of a
function, a method, an initializer or a function value that does not raise,
whatever its operands do. An explicit copy `x.copy()` and a list built from
another, `List[T](x)`, are such calls. What a case of a `union` gives away, and
the error that a handler takes, move into their variables, and are no such calls.
:::

:::readable MojoGrimoire.Elab.stripBlock_withoutDrop MojoGrimoire.Elab.stripBlock_unmadeCopy
*Theorem: the program stays the same.* Leaving out the copy changes only
the points of destruction: without them, the block is the one that was
written.
:::

```pins
MojoGrimoire.Elab.withoutDrop 17999205680192902051

MojoGrimoire.Elab.unmadeCopy 7718548162256539114

MojoGrimoire.Elab.buildsResult 18260102299065070115

MojoGrimoire.Elab.stripBlock_withoutDrop 10482088379847646443

MojoGrimoire.Elab.stripBlock_unmadeCopy 13988976940392890788

MojoGrimoire.Elab.copiesItself 16734709289272506187

MojoGrimoire.Elab.outlivesCopy 18165137722714255944
```
