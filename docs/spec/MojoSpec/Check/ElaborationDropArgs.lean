import VersoManual
import MojoGrimoire.Check.ElaborationDropArgs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Typing wrapped operands" =>

:::moduleDocs (fingerprint := "6382211568113999609")
:::

An operand is typed without the releases around it, so the typing of a wrapped operation is the typing of the operation with its operands wrapped. The typing of an operand, of a list of operands and of the own expressions of a call's arguments each track their source, and so do the arguments of a call once each argument does.

:::readable MojoGrimoire.Check.TypeCleanup.withDropsOf_nil MojoGrimoire.Check.TypeCleanup.holds_withDropsOf MojoGrimoire.Check.TypeCleanup.holds_wraps MojoGrimoire.Check.TypeCleanup.holds_inner MojoGrimoire.Check.TypeCleanup.holdsList_wraps (fingerprint := "14111450737596492635")
A wrapping with no releases is the operation itself. A wrapping holds a string or a call of `range` exactly where the expression it wraps does, also in a second wrapper and operand by operand.
:::

:::readable MojoGrimoire.Check.TypeCleanup.typeArg_drops MojoGrimoire.Check.TypeCleanup.typeArg_withDropsOf MojoGrimoire.Check.TypeCleanup.ownArgs_drops MojoGrimoire.Check.TypeCleanup.ownArgs_withDropsOf (fingerprint := "8827043358765603948")
An operand under releases is typed as the operand, and so is the own expression of an argument under releases.
:::

:::readable MojoGrimoire.Check.TypeCleanup.drops_sub MojoGrimoire.Check.TypeCleanup.Start.dropsOf MojoGrimoire.Check.TypeCleanup.Tracks.unknown MojoGrimoire.Check.TypeCleanup.typeArg_inner (fingerprint := "10408398814937414239")
What an operation releases is released by its wrapping, so a start for the wrapping is a start for the operation. A typing that ends in no type tracks once its own checks do. The right operand of `and` or `or` is typed as its wrapping, also in its second wrapper.
:::

:::readable MojoGrimoire.Check.TypeCleanup.typeArg_step MojoGrimoire.Check.TypeCleanup.typeArgs_step (fingerprint := "12909279208135806878")
The typing of an operand tracks at a wrapping of it when the induction holds below its measure: an operand that holds a string or a call of `range` is typed in its parts, a place and a literal with no type by their parts, and any other operand by its check. So does the typing of a list of operands.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Wraps.notDrops MojoGrimoire.Check.TypeCleanup.ownArgs_other MojoGrimoire.Check.TypeCleanup.ownArgs_step (fingerprint := "15566028454768441511")
A source expression is never under releases. The own expression of an argument that is no literal is typed as the argument, wrapped or not, and a literal by its elements, so the typing of the own expressions of arguments tracks at their wrappings.
:::

:::readable MojoGrimoire.Check.TypeCleanup.checkArgs_step (fingerprint := "2026208052259316955")
The arguments of a call track their wrappings once each argument does, with the places each is read from equal once the releases in their indices are erased, and the same marks.
:::
