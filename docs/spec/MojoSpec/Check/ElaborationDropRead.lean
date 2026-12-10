import VersoManual
import MojoGrimoire.Check.ElaborationDropRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading and transferring a wrapped place" =>

:::moduleDocs
:::

A place and a wrapping of it have the same type, the same root and the same path from it, since erasing the releases in the indices makes them equal. In two quiet states of the same shape, reading, copying and transferring the place therefore give the same type, and a transfer changes only the record of the root.

:::readable MojoGrimoire.Check.TypeCleanup.SameSuccess.ok
Two checks that succeed alike succeed with the same value and state.
:::

:::readable MojoGrimoire.Check.TypeCleanup.placeTy_wraps MojoGrimoire.Check.TypeCleanup.split_wraps MojoGrimoire.Check.TypeCleanup.indexed_wraps MojoGrimoire.Check.TypeCleanup.follows_placeTy
Places that are equal once erased have the same type, root, path, and passage through an element, and typing them in two states of the same shape gives the same type.
:::

:::readable MojoGrimoire.Check.TypeCleanup.use_readonly MojoGrimoire.Check.TypeCleanup.follows_use
Using a place by reference or by copy changes nothing on success, and in two quiet states of the same shape it gives the same type at a place and at a wrapping of it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.noOwn_readonly MojoGrimoire.Check.TypeCleanup.noOwn_lowered MojoGrimoire.Check.TypeCleanup.follows_noOwn
Whether a place has no origin of its own reads only its root's access mode, so it is the same in two states of the same shape, at a place and at a wrapping of it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.transferable_lowered
A place that may be transferred in one state may be in a quiet state of the same shape, with the same type, and the check changes neither state.
:::

:::readable MojoGrimoire.Check.TypeCleanup.set_lookup MojoGrimoire.Check.TypeCleanup.moved_lookup MojoGrimoire.Check.TypeCleanup.moved_root
Replacing the record of a visible binding by one with the same name, declared type and access mode keeps the shape; marking a place moved does so, and finds its root visible.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_transfer
Transferring a place and a wrapping of it, in two quiet states of the same shape, gives the same type and keeps the states of the same shape.
:::

```pins
MojoGrimoire.Check.TypeCleanup.SameSuccess.ok 14711368729758811047

MojoGrimoire.Check.TypeCleanup.placeTy_wraps 10489131366612490165

MojoGrimoire.Check.TypeCleanup.split_wraps 10029811095762569794

MojoGrimoire.Check.TypeCleanup.indexed_wraps 3353582582891092165

MojoGrimoire.Check.TypeCleanup.follows_placeTy 13715864645260411917

MojoGrimoire.Check.TypeCleanup.use_readonly 4437085245608456748

MojoGrimoire.Check.TypeCleanup.follows_use 2465867093827331615

MojoGrimoire.Check.TypeCleanup.noOwn_readonly 341003498368911580

MojoGrimoire.Check.TypeCleanup.noOwn_lowered 14932988668773652766

MojoGrimoire.Check.TypeCleanup.follows_noOwn 13246635909576855708

MojoGrimoire.Check.TypeCleanup.transferable_lowered 13783388068722095119

MojoGrimoire.Check.TypeCleanup.set_lookup 16100221282849028239

MojoGrimoire.Check.TypeCleanup.moved_lookup 10738242304986035161

MojoGrimoire.Check.TypeCleanup.moved_root 8414612300159912498

MojoGrimoire.Check.TypeCleanup.follows_transfer 5800702024715334352
```
