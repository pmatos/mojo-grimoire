import VersoManual
import MojoGrimoire.Check.Ownership
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking explicit ownership operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.literalArg MojoGrimoire.Check.literalArg_other MojoGrimoire.Check.sizeOf_literalArg_le MojoGrimoire.Check.argChecked MojoGrimoire.Check.checkArgLiteralDrops MojoGrimoire.Check.argChecked_place MojoGrimoire.Check.argChecked_other MojoGrimoire.Check.checkArgLiteralDrops_other MojoGrimoire.Check.forM_checkArgLiteralDrops_other MojoGrimoire.Check.sizeOf_argChecked_le
A call argument that the explicit form wrapped in the drops its literal build makes is checked as the literal itself; those drops are checked once the call's arguments are read and its getters loaded, before it changes any place. An operand of a literal, and a subscript's index, keep their own check with their drops, since no call reads their operation's arguments after them. An argument that is no wrapped literal defers no drops.
:::

:::readable MojoGrimoire.Check.checkGetterLoad MojoGrimoire.Check.checkGetterLoads MojoGrimoire.Check.finishGetterLoads MojoGrimoire.Check.loadLiteral MojoGrimoire.Check.finishCallWith MojoGrimoire.Check.finishCall
At load each getter reads its saved operands and executes its own destruction. The next operand sees the resulting state. Binary operations and printing load getters before other operands. An ordinary call follows its parameter priorities, and a fieldwise construction follows its field priorities. A collection literal loads its elements in their original order. When a call or `print` retains a literal operand, it also retains its getters. In `show([w[g.n]], bump_g(g))`, the call to `bump_g` can still use `g`. The getter takes the changed index by value and can then release `g`. A literal used immediately loads its own getters. A call that can raise needs a handler or permission to propagate the error. After this check, completing a function call rechecks captured arguments, loads pending getters, checks the drops of its literal arguments, and takes the places its `var` arguments transfer. Its changed places are determined in the resulting state and recorded in order. An `Int`-element temporary is then rechecked against those changes, before instantiation and use of the result.
:::

:::readable MojoGrimoire.Check.cannotEndPart
A variable ends with its full history of touches. For a proper part,
only touches strictly inside it count. A field moved from a whole owner
carries that touch even when another branch moves the owner whole.
For example, after moving `q.a` whole, filling `q.a.a` and moving
it away leaves nothing to destroy at the next assignment to `q.a`.
Overwriting the new `q.a.a` while it still holds a value is rejected.
:::

:::readable MojoGrimoire.Check.checkPartEnd MojoGrimoire.Check.checkReplaced MojoGrimoire.Check.checkReplaced_steps MojoGrimoire.Check.checkDrop MojoGrimoire.Check.checkDrop_steps
A strict destruction of owned storage requires the addressed value to be initialized. An element taken by a consuming loop owns its storage even though its binding is fixed. A conditional destruction may skip an empty slot. Every remaining initialized field and live part must permit destruction. The destroyed part then becomes empty. A standalone drop cannot destroy through an alias. Instantiation records a replacement through a bound reference at its normalized destruction statement. The old element that an assignment replaces before it builds the new value there may end, when the list may change, and ends nothing else. The steps that end a replaced value there read it and check its end, or reject a place that may not change, and the steps of a destruction record the destructor, look its receiver up, and then decide between the alias drop of the instantiation phase, the element it replaces and a strict destruction.
:::

:::readable MojoGrimoire.Check.locateReads MojoGrimoire.Check.locateReads_var MojoGrimoire.Check.locateReads_field MojoGrimoire.Check.locateReads_index MojoGrimoire.Check.locateReads_transferred
*Definition: what locating a place reads.* A place on a line of its own
is only located. A bare variable, or a field of one, is located without
reading a value: a value moved away may still be there. The subscript of
an element reads the list, the array or the $`\mathsf{Int}` it indexes,
and $`q\,\hat{}` borrows $`q`; each of those must be initialized. The
locating then goes on inside, so that an element of an element, or a field
after $`q\,\hat{}`, reads what it goes through.
:::

:::readable MojoGrimoire.Check.getterHasCleanup MojoGrimoire.Check.gettersHaveCleanup MojoGrimoire.Check.getterOperand
A struct subscript that has a getter and a setter is loaded after its operands are evaluated. Its own explicit cleanup and cleanup of getter arguments wait for that load. A literal containing a late getter has the same priority. A wrapped literal always has load work, so finding it ends this search without traversing its elements again. An ordinary operation needs no additional getter-lifetime check when none of its deferred getters carries cleanup.
:::

:::readable MojoGrimoire.Check.wrappedDrops MojoGrimoire.Check.endDrops MojoGrimoire.Check.readCaptured
Every annotated destruction checks the slot it names. The destructions around an expression are those due once its operands are read, those due once it is done, and those due after the temporaries it borrows end, in that order. A replacement call may destroy its assignment target through a mutable reference exactly once, after checking the value and each possible origin, and an element it assigns to exactly once, as a strict destruction of that element. The reference stays available for the store. A captured place, a filled temporary or the origins of a returned reference must remain available until the pending operand is read.
:::

:::readable MojoGrimoire.Check.readBorrowingArgs MojoGrimoire.Check.checkPreCall MojoGrimoire.Check.checkCleanup
A call loads its arguments, performs its pre-call destruction, and still needs the places it borrows when the callee starts. An ordinary by-value argument was already loaded. A named scalar literal passes its filled cell by place, so the cell must still be readable when the callee binds it, after sibling getters and pre-call destructions. A borrowed argument cannot overlap the old referent destroyed for an in-place result. Later destructions are checked after the call. A deferred getter or literal carries its entire sequence to its load.
:::

:::readable MojoGrimoire.Check.LoadOrder MojoGrimoire.Check.LoadOrder.param MojoGrimoire.Check.LoadOrder.rank MojoGrimoire.Check.callLoadOrder
An ordinary call first copies the non-getter values passed to `var` parameters. A fieldwise construction first copies non-getter operands into struct fields. Both then load deferred getters in argument order, followed by the other operands. A one-element literal of `Int` retains its getter as any literal does.
When a call borrows it through a named temporary, that cell is filled at
load. A call or `print` keeps a wrapped literal pending and releases
its places after loading its getters. A binary operation or a literal
loads a wrapped operand in the same order, releasing the wrapper's
places after its getters. The element order records the direct moves
of the enclosing operation and the literal. Their places have already
been checked against changes made while evaluating the operands. In
`print([b[0]], w[g.n], b^)` the getter still releases what it last uses.
The load of `b[0]` precedes the move of `b`, so it never reads the
empty location left by that move.
:::

```pins
MojoGrimoire.Check.literalArg 722534402837825305

MojoGrimoire.Check.literalArg_other 4139703810824957820

MojoGrimoire.Check.sizeOf_literalArg_le 9056138002528945693

MojoGrimoire.Check.argChecked 12149492617703753506

MojoGrimoire.Check.checkArgLiteralDrops 2900702678240864371

MojoGrimoire.Check.argChecked_place 9422944053843134848

MojoGrimoire.Check.argChecked_other 14039173900352866912

MojoGrimoire.Check.checkArgLiteralDrops_other 14081309004567021064

MojoGrimoire.Check.forM_checkArgLiteralDrops_other 1147483017435304642

MojoGrimoire.Check.sizeOf_argChecked_le 18093830912652741232

MojoGrimoire.Check.checkGetterLoad 10064672872736861338

MojoGrimoire.Check.checkGetterLoads 8832197412060276936

MojoGrimoire.Check.finishGetterLoads 6564530859392267186

MojoGrimoire.Check.loadLiteral 17352504147792269489

MojoGrimoire.Check.finishCallWith 15995510932369938851

MojoGrimoire.Check.finishCall 1802330982146611825

MojoGrimoire.Check.cannotEndPart 10485025801045004826

MojoGrimoire.Check.checkPartEnd 6222026380344664767

MojoGrimoire.Check.checkReplaced 6416651818247735344

MojoGrimoire.Check.checkReplaced_steps 4845752403557340343

MojoGrimoire.Check.checkDrop 653846134576428787

MojoGrimoire.Check.checkDrop_steps 15287914941138262230

MojoGrimoire.Check.locateReads 12979023838311985170

MojoGrimoire.Check.locateReads_var 8966227787395263606

MojoGrimoire.Check.locateReads_field 11799509767197206089

MojoGrimoire.Check.locateReads_index 13053958189326241922

MojoGrimoire.Check.locateReads_transferred 1106711062294287566

MojoGrimoire.Check.getterHasCleanup 13940514985306307262

MojoGrimoire.Check.gettersHaveCleanup 16143990253727495160

MojoGrimoire.Check.getterOperand 10569888460996214266

MojoGrimoire.Check.wrappedDrops 1149279535064963243

MojoGrimoire.Check.endDrops 388654497087149935

MojoGrimoire.Check.readCaptured 17893532050622419909

MojoGrimoire.Check.readBorrowingArgs 18408008773363255460

MojoGrimoire.Check.checkPreCall 8197348370966663512

MojoGrimoire.Check.checkCleanup 12290363168517308634

MojoGrimoire.Check.LoadOrder 10348584991150669485

MojoGrimoire.Check.LoadOrder.param 6259513587203259507

MojoGrimoire.Check.LoadOrder.rank 12975817864549742125

MojoGrimoire.Check.callLoadOrder 9651607826261843126
```
