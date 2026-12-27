import VersoManual
import MojoGrimoire.Check.LiteralMoves
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.LiteralMoves` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "What literals among arguments move: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.typedLiteral MojoGrimoire.Check.leftToRead MojoGrimoire.Check.listLeftToRead MojoGrimoire.Check.heldRead MojoGrimoire.Check.literalReads MojoGrimoire.Check.literalListReads
*Definition: what waits for the call.* A variable or a field that is an argument is read by the call itself, once
every argument is evaluated. So is what a function was passed that returns a reference to it, as `b` in `f(first(b))`.
A name that a `ref` declares stands for what it is bound to as well (`throughRefs`). What a call, an operator or `copy()` makes is there before.
:::

:::readable MojoGrimoire.Check.BodyNames MojoGrimoire.Check.boundRefs MojoGrimoire.Check.blockRefs MojoGrimoire.Check.throughRefs
*Definition: the references of a body.* Each `ref r = e` of a body, in any branch, binds `r` to the places that `e` names.
:::

:::readable MojoGrimoire.Check.copiedInTurn MojoGrimoire.Check.withCopies MojoGrimoire.Check.readAfter MojoGrimoire.Check.movedArgument
*Rule: a value that a literal moves is gone for the call.* Once the arguments are evaluated, the list literals among
them are built, in the order of the parameters, and in the same order a place is copied for a `var` parameter, unless
its type is used by value. All other places are read after that, and those of transfers. A place that a literal has moved by then is
`uninitializedUse`:

```
f([b^], b)          # error
f(b.n, [b^])        # error
f([b^], g(b))       # g(b) comes first
f([b], [b^])        # the first literal copies b
```
:::

:::readable MojoGrimoire.Check.movedTwice
*Rule: one literal moves a place once.* Two transfers of one place in a literal, or of a place and a part of it,
as in `[b^, b^]`, are `argumentExclusivity`.
:::

:::readable MojoGrimoire.Check.choosing MojoGrimoire.Check.literalClash MojoGrimoire.Check.literalClashes MojoGrimoire.Check.clashAt MojoGrimoire.Check.clashStmt MojoGrimoire.Check.clashBlock MojoGrimoire.Check.checkLiteralMoves MojoGrimoire.Check.withLiteralMoves
*Rule: where literals are arguments.* Both rules hold in every call of a body, whatever holds the call: a function,
a method, whose receiver is read like an argument, a function that a variable holds, and an operator with two operands. The elements of a literal are
made in turn like literals among arguments, so `[[b^], [b]]` is an error too. A conditional makes only what it chooses. The
first such error of a program comes after the other errors of its ownership, but in one body it comes before that of a value left in part.
:::

```pins

MojoGrimoire.Check.typedLiteral 2724598698507009726

MojoGrimoire.Check.leftToRead 13552873874417541990

MojoGrimoire.Check.listLeftToRead 15923789608520294491

MojoGrimoire.Check.heldRead 2942444358593132002

MojoGrimoire.Check.literalReads 3158338240410108821

MojoGrimoire.Check.literalListReads 6815715358923904474

MojoGrimoire.Check.BodyNames 11015766877159025973

MojoGrimoire.Check.boundRefs 14953429269186086493

MojoGrimoire.Check.blockRefs 4791976845079834440

MojoGrimoire.Check.throughRefs 17345777747737142835

MojoGrimoire.Check.copiedInTurn 14442248471428272250

MojoGrimoire.Check.withCopies 10275072908470822656

MojoGrimoire.Check.readAfter 6335334163187981934

MojoGrimoire.Check.movedArgument 7884584928346481177

MojoGrimoire.Check.movedTwice 13811456930320006393

MojoGrimoire.Check.choosing 5940163684975303156

MojoGrimoire.Check.literalClash 10847767487317152193

MojoGrimoire.Check.literalClashes 1820230712913303694

MojoGrimoire.Check.clashAt 3741916472131048657

MojoGrimoire.Check.clashStmt 16440931157265472465

MojoGrimoire.Check.clashBlock 12524636441271119951

MojoGrimoire.Check.checkLiteralMoves 17448294192067343563

MojoGrimoire.Check.withLiteralMoves 8744309373669948173
```
