import VersoManual
import MojoGrimoire.Check.Ownership
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking explicit ownership operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.checkArgLiteralDrops MojoGrimoire.Check.checkArgLiteralDrops_other MojoGrimoire.Check.forM_checkArgLiteralDrops_other
The drops that a literal argument's build makes are checked once the call's arguments are read and its getters loaded, before it changes any place. An argument that is no wrapped literal defers no drops.
:::

:::readable MojoGrimoire.Check.buildArg MojoGrimoire.Check.argLocs
A literal argument is read again once it is built. One that stands is built where it is evaluated: the places that its elements transfer are uninitialized from then on, so an index that reads such a place is rejected. The literal that a subscript assignment assigns also loads its getters and makes its own drops there, and leaves nothing for the call to read.
:::

:::readable MojoGrimoire.Check.checkGetterLoad MojoGrimoire.Check.checkGetterLoads MojoGrimoire.Check.finishGetterLoads MojoGrimoire.Check.loadLiteral MojoGrimoire.Check.backDrops MojoGrimoire.Check.finishCallWith MojoGrimoire.Check.finishCall
At load each getter reads its saved operands, a marked element of an `Int` reads its base and makes its drops, builds its literal arguments, and executes its own destruction and that of the places that those literals read last. The next operand sees the resulting state. Binary operations and printing load getters and literals, in operand order, before other operands, but a comparison calls a getter on its right before it builds a literal on its left. An ordinary call follows its parameter priorities, and a fieldwise construction follows its field priorities. A collection literal loads its elements in their original order. When a call or `print` retains a literal operand, it also retains its getters. In `show([w[g.n]], bump_g(g))`, the call to `bump_g` can still use `g`. The getter takes the changed index by value and can then release `g`. A literal used immediately loads its own getters. One that stands built the literals among its elements in their turn, with their getters and their drops, so it reads only its other elements then. A call that can raise needs a handler or permission to propagate the error. After this check, completing a function call rechecks captured arguments, but one built in its turn (`argInTurn`), loads pending getters, checks the drops of its literal arguments, and takes the places its `var` arguments transfer. Its changed places are determined in the resulting state. Once its steps are checked (`settleSteps`), they are recorded in order, after those of its late getters; a late getter that is an operand of an operation leaves its own to that operation (`recordCall`). An `Int`-element temporary is then rechecked against those changes, before instantiation and use of the result. A `mut` argument stored back once the call is done, a subscript whose setter stores it or an element of an `Int` (`loadsBack`), skips that load: after the recheck, the last such argument first, its index's getters read their operands again and destroy what they last use, and then its own drops are made (`backDrops`).
:::

:::readable MojoGrimoire.Check.cannotEndPart
A variable ends with its full history of touches. For a proper part,
only touches strictly inside it count. A field moved from a whole owner
carries that touch even when another branch moves the owner whole.
For example, after moving `q.a` whole, filling `q.a.a` and moving
it away leaves nothing to destroy at the next assignment to `q.a`.
Overwriting the new `q.a.a` while it still holds a value is rejected.
A tuple taken apart by a pattern may always end, with what is left in it.
:::

:::readable MojoGrimoire.Check.checkPartEnd MojoGrimoire.Check.checkReplaced MojoGrimoire.Check.checkReplaced_steps MojoGrimoire.Check.checkDrop MojoGrimoire.Check.checkDrop_steps
A strict destruction of owned storage requires the addressed value to be initialized. An element taken by a consuming loop owns its storage even though its binding is fixed. A conditional destruction may skip an empty slot. Every remaining initialized field and live part must permit destruction, but a conditional destruction of a value being built, which an error leaves partly built, ends only the fields it holds. The destroyed part then becomes empty. A standalone drop cannot destroy through an alias. Instantiation records a replacement through a bound reference at its normalized destruction statement. The old element that an assignment replaces before it builds the new value there may end, when the list may change, and ends nothing else. The steps that end a replaced value there read it and check its end, or reject a place that may not change, and the steps of a destruction record the destructor, look its receiver up, and then decide between the alias drop of the instantiation phase, the element it replaces and a strict destruction.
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

:::readable MojoGrimoire.Check.getterHasCleanup MojoGrimoire.Check.gettersHaveCleanup
A struct subscript that has a getter and a setter is loaded after its operands are evaluated, and so is a marked element of an `Int`, whose drops wait for that load. Its own explicit cleanup and cleanup of getter arguments wait for that load. A wrapped literal always has load work, so finding it ends this search without traversing its elements again. An ordinary operation needs no additional getter-lifetime check when none of its deferred getters carries cleanup.
:::

:::readable MojoGrimoire.Check.wrappedDrops MojoGrimoire.Check.endDrops MojoGrimoire.Check.readCaptured
Every annotated destruction checks the slot it names. The destructions around an expression are those due once its operands are read, those due once it is done, and those due after the temporaries it borrows end, in that order. A replacement call may destroy its assignment target through a mutable reference exactly once, after checking the value and each possible origin, and an element it assigns to exactly once, as a strict destruction of that element. The reference stays available for the store. A captured place, a filled temporary or the origins of a returned reference must remain available until the pending operand is read.
:::

:::readable MojoGrimoire.Check.readBorrowingArgs MojoGrimoire.Check.checkPreCall MojoGrimoire.Check.checkCleanup
A call loads its arguments, performs its pre-call destruction, and still needs the places it borrows when the callee starts. An ordinary by-value argument was already loaded. A named scalar literal passes its filled cell by place, so the cell must still be readable when the callee binds it, after sibling getters and pre-call destructions. A copy of a place, with or without `.copy()`, borrows its source in the same way. A borrowed argument cannot overlap the old referent destroyed for an in-place result. Later destructions are checked after the call, that of the target of an assignment among them, which what the call's reference points to cannot overlap. A deferred getter or literal, or a marked element of an `Int`, carries its entire sequence to its load. An inner literal of one that stands is not deferred: it makes its own drops once it is built.
:::

```pins
MojoGrimoire.Check.checkArgLiteralDrops 14291315677262866503

MojoGrimoire.Check.checkArgLiteralDrops_other 14081309004567021064

MojoGrimoire.Check.forM_checkArgLiteralDrops_other 1147483017435304642

MojoGrimoire.Check.checkGetterLoad 12374421078721843977

MojoGrimoire.Check.checkGetterLoads 11026810775649490352

MojoGrimoire.Check.finishGetterLoads 5354079752838919753

MojoGrimoire.Check.loadLiteral 2415552755082342207

MojoGrimoire.Check.finishCallWith 11608012522026618242

MojoGrimoire.Check.finishCall 16589337394106669992

MojoGrimoire.Check.cannotEndPart 16604848654402558483

MojoGrimoire.Check.checkPartEnd 14370700314392928892

MojoGrimoire.Check.checkReplaced 2122142527212561029

MojoGrimoire.Check.checkReplaced_steps 4845752403557340343

MojoGrimoire.Check.checkDrop 11215100653634317530

MojoGrimoire.Check.checkDrop_steps 6473483208290778579

MojoGrimoire.Check.locateReads 10121853138258278728

MojoGrimoire.Check.locateReads_var 8966227787395263606

MojoGrimoire.Check.locateReads_field 11799509767197206089

MojoGrimoire.Check.locateReads_index 13053958189326241922

MojoGrimoire.Check.locateReads_transferred 1106711062294287566

MojoGrimoire.Check.getterHasCleanup 13805769611002795943

MojoGrimoire.Check.gettersHaveCleanup 2726171609443579450

MojoGrimoire.Check.wrappedDrops 6983683500665668248

MojoGrimoire.Check.endDrops 15623256809939756673

MojoGrimoire.Check.readCaptured 6595166674905433734

MojoGrimoire.Check.readBorrowingArgs 15349646783812476718

MojoGrimoire.Check.checkPreCall 2296720043455556488

MojoGrimoire.Check.checkCleanup 8103110576015559921

MojoGrimoire.Check.buildArg 14188451260468337648

MojoGrimoire.Check.argLocs 8351744309741074531

MojoGrimoire.Check.backDrops 8455324671365781826
```
