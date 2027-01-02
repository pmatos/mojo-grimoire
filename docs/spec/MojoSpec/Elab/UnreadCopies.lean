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
value of a type parameter (`copiedAt`) and the copy of
the target of a pointer into the variable that the pointer may point to. So is
a copy through a reference that may refer to the old value of what it fills
(`outlivesCopy`): `y = y` copies a value of a type parameter before the old one dies, and
`a = same(a)` copies $`a` though nothing reads it later. A variable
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

:::readable MojoGrimoire.Elab.raisesResult MojoGrimoire.Elab.fillsStmt MojoGrimoire.Elab.fillsBlock MojoGrimoire.Elab.shiftedDrop MojoGrimoire.Elab.shiftedPast MojoGrimoire.Elab.shiftedMark MojoGrimoire.Elab.unshifted MojoGrimoire.Elab.moveRuns
*Rule: a result of a call that may raise, which nothing uses.* The call builds the value in its variable when a statement
of the same block uses or assigns the variable. When none does, the value moves once more, after the arguments without a name
have died, and dies there (`shiftedMark`, `unshifted`). What only a handler of the error still needed dies before that move too.
Only a move that may run code of the program counts (`moveRuns`): one of a struct that is not passed in registers,
in a program with an initializer `__init__(out self, *, deinit move: Self)`.
:::

:::readable MojoGrimoire.Elab.callParts MojoGrimoire.Elab.givesValue MojoGrimoire.Elab.endsBefore
*Rule: a result that no name takes.* `next(it)` as a statement of its own gives a value that nothing keeps. When the call may raise, this value
dies after the arguments of the call, and after the variables whose last use is the call. The result of a call
that cannot raise dies before them.
:::

:::readable MojoGrimoire.Elab.stripBlock_shiftedDrop MojoGrimoire.Elab.stripBlock_shiftedPast MojoGrimoire.Elab.stripBlock_dropWhile MojoGrimoire.Elab.stripBlock_endsBefore
*Theorem: these keep the program too.* Without the points of destruction, the block is the one that was written.
:::

```pins
MojoGrimoire.Elab.shiftedPast 4533644254870514035

MojoGrimoire.Elab.stripBlock_shiftedPast 3901804884663139410

MojoGrimoire.Elab.withoutDrop 17999205680192902051

MojoGrimoire.Elab.unmadeCopy 4554078375413130909

MojoGrimoire.Elab.buildsResult 424029034551762338

MojoGrimoire.Elab.stripBlock_withoutDrop 10482088379847646443

MojoGrimoire.Elab.stripBlock_unmadeCopy 13988976940392890788

MojoGrimoire.Elab.copiesItself 16734709289272506187

MojoGrimoire.Elab.outlivesCopy 18165137722714255944

MojoGrimoire.Elab.raisesResult 2988426502638485494

MojoGrimoire.Elab.fillsStmt 7025368893375369558

MojoGrimoire.Elab.fillsBlock 14434823429561130438

MojoGrimoire.Elab.shiftedDrop 14967041626504997459

MojoGrimoire.Elab.callParts 14673100732496774407

MojoGrimoire.Elab.givesValue 18125033496598391975

MojoGrimoire.Elab.endsBefore 9659381352743177287

MojoGrimoire.Elab.stripBlock_shiftedDrop 8223555535718023108

MojoGrimoire.Elab.stripBlock_dropWhile 3746902550493577535

MojoGrimoire.Elab.stripBlock_endsBefore 12790750649280070317

MojoGrimoire.Elab.shiftedMark 15525116537421784794

MojoGrimoire.Elab.unshifted 1347894871466141278

MojoGrimoire.Elab.moveRuns 11394639686153681576
```
