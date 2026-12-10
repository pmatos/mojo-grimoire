import VersoManual
import MojoGrimoire.Check.ElaborationDropArgs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Typing wrapped operands" =>

:::moduleDocs
:::

An operand is typed without the releases around it, so the typing of a wrapped operation is the typing of the operation with its operands wrapped. The typing of an operand, of a list of operands and of the own expressions of a call's arguments each track their source, and so do the arguments of a call once each argument does.

:::readable MojoGrimoire.Check.TypeCleanup.withDropsOf_nil MojoGrimoire.Check.TypeCleanup.holds_withDropsOf MojoGrimoire.Check.TypeCleanup.holds_wraps MojoGrimoire.Check.TypeCleanup.holds_inner MojoGrimoire.Check.TypeCleanup.holdsList_wraps
A wrapping with no releases is the operation itself. A wrapping holds a string or a call of `range` exactly where the expression it wraps does, also in a second wrapper and operand by operand.
:::

:::readable MojoGrimoire.Check.TypeCleanup.typeArg_drops MojoGrimoire.Check.TypeCleanup.typeArg_withDropsOf MojoGrimoire.Check.TypeCleanup.ownArgs_drops MojoGrimoire.Check.TypeCleanup.ownArgs_withDropsOf
An operand under releases is typed as the operand, and so is the own expression of an argument under releases.
:::

:::readable MojoGrimoire.Check.TypeCleanup.drops_sub MojoGrimoire.Check.TypeCleanup.Start.dropsOf MojoGrimoire.Check.TypeCleanup.Tracks.unknown MojoGrimoire.Check.TypeCleanup.typeArg_inner
What an operation releases is released by its wrapping, so a start for the wrapping is a start for the operation. A typing that ends in no type tracks once its own checks do. The right operand of `and` or `or` is typed as its wrapping, also in its second wrapper.
:::

:::readable MojoGrimoire.Check.TypeCleanup.typeArg_step MojoGrimoire.Check.TypeCleanup.typeArgs_step
The typing of an operand tracks at a wrapping of it when the induction holds below its measure: an operand that holds a string or a call of `range` is typed in its parts, a place and a literal with no type by their parts, and any other operand by its check. So does the typing of a list of operands.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Wraps.notDrops MojoGrimoire.Check.TypeCleanup.ownArgs_other MojoGrimoire.Check.TypeCleanup.ownArgs_step
A source expression is never under releases. The own expression of an argument that is no literal is typed as the argument, wrapped or not, and a literal by its elements, so the typing of the own expressions of arguments tracks at their wrappings.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Tracks.agrees MojoGrimoire.Check.TypeCleanup.checkArgs_step
Steps that succeed exactly where two steps that track each other do track each other too. The arguments of a call track their wrappings once each argument does, whether or not its match waits for the arguments after it, with the places each is read from equal once the releases in their indices are erased, and the same marks.
:::

```pins
MojoGrimoire.Check.TypeCleanup.withDropsOf_nil 1531710570849672219

MojoGrimoire.Check.TypeCleanup.holds_withDropsOf 17070537941196473991

MojoGrimoire.Check.TypeCleanup.holds_wraps 12637765516160349251

MojoGrimoire.Check.TypeCleanup.holds_inner 10835287609477021595

MojoGrimoire.Check.TypeCleanup.holdsList_wraps 15712646356775259735

MojoGrimoire.Check.TypeCleanup.typeArg_drops 2925052961462243420

MojoGrimoire.Check.TypeCleanup.typeArg_withDropsOf 12631582724133860203

MojoGrimoire.Check.TypeCleanup.ownArgs_drops 2235996232786206891

MojoGrimoire.Check.TypeCleanup.ownArgs_withDropsOf 7323802042922614419

MojoGrimoire.Check.TypeCleanup.drops_sub 17254856873997057858

MojoGrimoire.Check.TypeCleanup.Start.dropsOf 5334370278903848812

MojoGrimoire.Check.TypeCleanup.Tracks.unknown 11452695546347048884

MojoGrimoire.Check.TypeCleanup.typeArg_inner 8818452633004563242

MojoGrimoire.Check.TypeCleanup.typeArg_step 8914725167526368082

MojoGrimoire.Check.TypeCleanup.typeArgs_step 6521926040606250607

MojoGrimoire.Check.TypeCleanup.Wraps.notDrops 3723112279285297006

MojoGrimoire.Check.TypeCleanup.ownArgs_other 2610557136803683779

MojoGrimoire.Check.TypeCleanup.ownArgs_step 11458797247315405122

MojoGrimoire.Check.TypeCleanup.checkArgs_step 2026208052259316955

MojoGrimoire.Check.TypeCleanup.Tracks.agrees 6797087038372007768
```
