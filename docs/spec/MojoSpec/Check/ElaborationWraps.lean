import VersoManual
import MojoGrimoire.Check.ElaborationWraps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Where releases are placed" =>

:::moduleDocs
:::

The explicit form of an expression is made in two passes. The first names the temporaries that a returned reference may point into. The second wraps each operation, a call, a method call, an operator, a list literal other than one of `Int`s, a list built from an iterable or an explicit copy, in the releases due at it. The right operand of `and` and `or`, and an index, may also carry the releases due once they are done, in a second wrapper. Nothing else changes form. The relations below say exactly where releases may appear, so that a result about the explicit form needs only their positions, not the choice of what each releases.

:::readable MojoGrimoire.Check.TypeCleanup.placeDropFree MojoGrimoire.Check.TypeCleanup.exprDropFree MojoGrimoire.Check.TypeCleanup.listDropFree
*Definition: free of releases.* A place, an expression or a list of operands is free of releases when no release appears in it, its indices and operands included, and the callee of a call of a value; a function used as a value is.
:::

:::readable MojoGrimoire.Check.TypeCleanup.IndexHeld MojoGrimoire.Check.TypeCleanup.WrapsPlace MojoGrimoire.Check.TypeCleanup.WrapsInner MojoGrimoire.Check.TypeCleanup.Wraps MojoGrimoire.Check.TypeCleanup.WrapsList
*Definition: a wrapping.* A place wraps another when it has the same variable, fields, subscripts and transfers, and each index wraps the other's; an index sits inside a second wrapper only when it holds a hidden cell. An inner operand wraps another when it is a wrapping of it, or a wrapping of it inside a second wrapper that releases places once it is done; an assigned index that is a bare place also wraps it inside one wrapper that releases the slots whose last use it is, once it is read. An expression wraps another when it has the same form: literals, and a function used as a value, are the same; a place, a transfer and a filled cell keep their form around a wrapping of their place or value; an operation, with its operands and place wrapped, the callee of a call of a value among them, may sit inside a release with any places to release before its call, early after it, and after it, but a literal of `Int`s is never wrapped, nor is a constant negation or arithmetic operation, which uses no place. A short-circuit operation releases nothing early, and its right operand is an inner operand. A list of operands wraps another, element by element.
:::

:::readable MojoGrimoire.Check.TypeCleanup.fold_empty MojoGrimoire.Check.TypeCleanup.drops_empty MojoGrimoire.Check.TypeCleanup.Wraps.held
An operation whose operands use no place directly releases nothing around it. A wrapping is never itself a second wrapper.
:::

```pins
MojoGrimoire.Check.TypeCleanup.placeDropFree 9523736475195173115

MojoGrimoire.Check.TypeCleanup.exprDropFree 1707117883819334504

MojoGrimoire.Check.TypeCleanup.listDropFree 525142284429726196

MojoGrimoire.Check.TypeCleanup.IndexHeld 4659479301068048973

MojoGrimoire.Check.TypeCleanup.WrapsPlace 1239643621942740386

MojoGrimoire.Check.TypeCleanup.WrapsInner 8887409118226519085

MojoGrimoire.Check.TypeCleanup.Wraps 5317539679016217544

MojoGrimoire.Check.TypeCleanup.WrapsList 5051491274334903195

MojoGrimoire.Check.TypeCleanup.fold_empty 12203679279526814062

MojoGrimoire.Check.TypeCleanup.drops_empty 2724820966006962866

MojoGrimoire.Check.TypeCleanup.Wraps.held 18016323208523980546
```
