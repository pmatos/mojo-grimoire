import VersoManual
import MojoGrimoire.Check.ElaborationDropRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading and transferring a wrapped place" =>

:::moduleDocs (fingerprint := "11356714403177570746")
:::

A place and a wrapping of it have the same type, the same root and the same path from it, since erasing the releases in the indices makes them equal. In two quiet states of the same shape, reading, copying and transferring the place therefore give the same type, and a transfer changes only the record of the root.

:::readable MojoGrimoire.Check.TypeCleanup.SameSuccess.ok (fingerprint := "14711368729758811047")
Two checks that succeed alike succeed with the same value and state.
:::

:::readable MojoGrimoire.Check.TypeCleanup.placeTy_wraps MojoGrimoire.Check.TypeCleanup.split_wraps MojoGrimoire.Check.TypeCleanup.indexed_wraps MojoGrimoire.Check.TypeCleanup.follows_placeTy (fingerprint := "15433305631222752200")
Places that are equal once erased have the same type, root, path, and passage through an element, and typing them in two states of the same shape gives the same type.
:::

:::readable MojoGrimoire.Check.TypeCleanup.use_readonly MojoGrimoire.Check.TypeCleanup.follows_use (fingerprint := "10791960503061727592")
Using a place by reference or by copy changes nothing on success, and in two quiet states of the same shape it gives the same type at a place and at a wrapping of it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.noOwn_readonly MojoGrimoire.Check.TypeCleanup.noOwn_lowered MojoGrimoire.Check.TypeCleanup.follows_noOwn (fingerprint := "1515119073872101810")
Whether a place has no origin of its own reads only its root's access mode, so it is the same in two states of the same shape, at a place and at a wrapping of it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.transferable_lowered (fingerprint := "13783388068722095119")
A place that may be transferred in one state may be in a quiet state of the same shape, with the same type, and the check changes neither state.
:::

:::readable MojoGrimoire.Check.TypeCleanup.set_lookup MojoGrimoire.Check.TypeCleanup.moved_lookup MojoGrimoire.Check.TypeCleanup.moved_root (fingerprint := "5820659667771690076")
Replacing the record of a visible binding by one with the same name, declared type and access mode keeps the shape; marking a place moved does so, and finds its root visible.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_transfer (fingerprint := "5800702024715334352")
Transferring a place and a wrapping of it, in two quiet states of the same shape, gives the same type and keeps the states of the same shape.
:::
