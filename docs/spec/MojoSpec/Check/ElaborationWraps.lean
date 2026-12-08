import VersoManual
import MojoGrimoire.Check.ElaborationWraps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Where releases are placed" =>

:::moduleDocs (fingerprint := "9647750175929001832")
:::

The explicit form of an expression is made in two passes. The first names the temporaries that a returned reference may point into. The second wraps each operation, a call, a method call, an operator, a list literal other than one of `Int`s, a list built from an iterable or an explicit copy, in the releases due at it. The right operand of `and` and `or`, and an index, may also carry the releases due once they are done, in a second wrapper. Nothing else changes form. The relations below say exactly where releases may appear, so that a result about the explicit form needs only their positions, not the choice of what each releases.

:::readable MojoGrimoire.Check.TypeCleanup.placeDropFree MojoGrimoire.Check.TypeCleanup.exprDropFree MojoGrimoire.Check.TypeCleanup.listDropFree (fingerprint := "14154470527586475103")
*Definition: free of releases.* A place, an expression or a list of operands is free of releases when no release appears in it, its indices and operands included.
:::

:::readable MojoGrimoire.Check.TypeCleanup.IndexHeld MojoGrimoire.Check.TypeCleanup.WrapsPlace MojoGrimoire.Check.TypeCleanup.WrapsInner MojoGrimoire.Check.TypeCleanup.Wraps MojoGrimoire.Check.TypeCleanup.WrapsList (fingerprint := "15227017948467494882")
*Definition: a wrapping.* A place wraps another when it has the same variable, fields, subscripts and transfers, and each index wraps the other's; an index sits inside a second wrapper only when it holds a hidden cell. An inner operand wraps another when it is a wrapping of it, or a wrapping of it inside a second wrapper that releases places once it is done. An expression wraps another when it has the same form: literals are the same; a place, a transfer and a filled cell keep their form around a wrapping of their place or value; an operation, with its operands and place wrapped, may sit inside a release with any places to release before its call, early after it, and after it, but a literal of `Int`s is never wrapped, nor is a constant negation or arithmetic operation, which uses no place. A short-circuit operation releases nothing early, and its right operand is an inner operand. A list of operands wraps another, element by element.
:::

:::readable MojoGrimoire.Check.TypeCleanup.fold_empty MojoGrimoire.Check.TypeCleanup.drops_empty MojoGrimoire.Check.TypeCleanup.Wraps.held (fingerprint := "6804399604742344426")
An operation whose operands use no place directly releases nothing around it. A wrapping is never itself a second wrapper.
:::

:::readable MojoGrimoire.Check.TypeCleanup.wraps_refl MojoGrimoire.Check.TypeCleanup.wrapsList_refl MojoGrimoire.Check.TypeCleanup.wrapsPlace_refl MojoGrimoire.Check.TypeCleanup.inner_wraps (fingerprint := "9200761863201630993")
An expression, a list or a place free of releases wraps itself: each operation sits inside a release with nothing to release, which is no wrapper at all. An operand, followed by a second wrapper only when there is something to release once it is done, is an inner operand.
:::


:::readable MojoGrimoire.Check.TypeCleanup.elabExpr_wraps MojoGrimoire.Check.TypeCleanup.elabOps_wraps MojoGrimoire.Check.TypeCleanup.elabLate_wraps MojoGrimoire.Check.TypeCleanup.elabPlace_wraps (fingerprint := "10783420689525242074")
The second pass wraps an expression free of releases, whatever it is given as live afterwards and at the top of a statement or not; it wraps each operand of a list, each subscript read late, and each place, whether or not the releases after its last index are deferred. A constant operation gets no releases, and an index gets a second wrapper only for the hidden cells made inside it.
:::
