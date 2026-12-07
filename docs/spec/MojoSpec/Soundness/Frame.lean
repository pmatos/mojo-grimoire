import VersoManual
import MojoGrimoire.Soundness.Frame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Store slots" =>

:::moduleDocs (fingerprint := "11608833013859274078")
:::

A binding and a field path locate a slot in the store, whatever it holds.

:::readable MojoGrimoire.Soundness.slotAt (fingerprint := "11608833013859274078")
Following a binding through its store location, its reference path and the field path locates a slot. The slot may contain a blank.
:::
