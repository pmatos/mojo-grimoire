import VersoManual
import MojoGrimoire.Check.ElaborationTypePreCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destructions before a call" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TypeCleanup.Readable MojoGrimoire.Check.TypeCleanup.Readable.extends MojoGrimoire.Check.TypeCleanup.readable_reads
A place is readable when it is typed, its variable is visible and so are the origins of a reference variable. Readability survives any change that keeps the visible declarations. A readable place reads, in a quiet state, without changing anything.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Borrows MojoGrimoire.Check.TypeCleanup.Borrows.same MojoGrimoire.Check.TypeCleanup.apart_none
An argument is borrowed safely across a set of replaced places when it is readable and none of its possible places overlaps a replaced one. A named place gives its possible places, a temporary cell gives none, and any other argument gives the locations it reports. Those are the same in every state of the same shape, so safe borrowing survives any change of the same shape. A list of places that overlaps no replaced one has no overlapping member.
:::

:::readable MojoGrimoire.Check.TypeCleanup.captured_loop MojoGrimoire.Check.TypeCleanup.borrow_read MojoGrimoire.Check.TypeCleanup.ok_bind MojoGrimoire.Check.TypeCleanup.quiet_borrows
In a quiet state, every argument borrowed at the callee's entry that is borrowed safely is read again without changing anything, and overlaps no replaced place. The check of the borrowed arguments then succeeds and keeps the state.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Replaced MojoGrimoire.Check.TypeCleanup.replaced_same MojoGrimoire.Check.TypeCleanup.pre_borrows MojoGrimoire.Check.TypeCleanup.Same.aimed
The places replaced before a call are those that the assigned reference may point into, when the destructions before the call include the target and the target's variable is a reference; otherwise there are none. They are the same in two states of the same shape. Finding them changes nothing, so the borrowed arguments are checked against them in the state that the destructions leave.
:::

:::readable MojoGrimoire.Check.TypeCleanup.pre_call MojoGrimoire.Check.TypeCleanup.pre_method
In a quiet state outside instantiation, the destructions before a free call or a method call succeed and keep the shape of the state. They may include the in-place destruction of the old target of an assignment through a local reference, whose variable is visible. Every argument the callee borrows at entry must be borrowed safely across the replaced places. A method's receiver is typed, and it is borrowed through `self` like any other argument.
:::

:::readable MojoGrimoire.Check.TypeCleanup.wrapped_call
An expression other than a binary operation, such as a call or method call, with destructions once its operands are read, once it is done and after the temporaries it borrows end, has the type of the same expression without them, and keeps the shape of the state. This holds when the destructions due before it is performed succeed and keep the shape, and the later ones are of destructible places.
:::

```pins
MojoGrimoire.Check.TypeCleanup.Readable 11986635471686608534

MojoGrimoire.Check.TypeCleanup.Readable.extends 17199125839798011200

MojoGrimoire.Check.TypeCleanup.readable_reads 4845005847297228791

MojoGrimoire.Check.TypeCleanup.Borrows 14196986419761401649

MojoGrimoire.Check.TypeCleanup.Borrows.same 14332531473117952961

MojoGrimoire.Check.TypeCleanup.apart_none 11616667342726377749

MojoGrimoire.Check.TypeCleanup.captured_loop 9670932725412777298

MojoGrimoire.Check.TypeCleanup.borrow_read 11991363480307528503

MojoGrimoire.Check.TypeCleanup.ok_bind 5335598412901493732

MojoGrimoire.Check.TypeCleanup.quiet_borrows 11273437096869332705

MojoGrimoire.Check.TypeCleanup.Replaced 4393552199977999192

MojoGrimoire.Check.TypeCleanup.replaced_same 7540930694872042304

MojoGrimoire.Check.TypeCleanup.pre_borrows 4792473582390901572

MojoGrimoire.Check.TypeCleanup.Same.aimed 8060403749347243674

MojoGrimoire.Check.TypeCleanup.pre_call 13795526911835012580

MojoGrimoire.Check.TypeCleanup.pre_method 6362365755794007358

MojoGrimoire.Check.TypeCleanup.wrapped_call 14113702945051802149
```
