import VersoManual
import MojoGrimoire.Soundness.Frame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checker frames and store slots" =>

:::moduleDocs (fingerprint := "17208425244013883903")
:::

The relation between one frame of validation, execution's environment and
the store. It describes the fields of a partially initialized object
separately. A join can leave a slot definitely initialized, definitely
empty, or possibly in either state.

:::readable MojoGrimoire.Soundness.ValueAt (fingerprint := "17707899744951322184")
A complete value has its declared core type. Struct values match the declared field names in order and the type of each field. Lists and arrays contain elements of their element type, and an array also has its declared length.
:::

:::readable MojoGrimoire.Soundness.FitsSlot (fingerprint := "5140033484630302089")
Even a possibly initialized slot can only contain a compatible value. A scalar is blank or has a value of its own type. A partially constructed struct retains its declared field layout and each field contains compatible storage.
:::

:::readable MojoGrimoire.Soundness.slotAt (fingerprint := "11608833013859274078")
Following a binding through its store location, its reference path and the field path locates a slot. The slot may contain a blank.
:::

:::readable MojoGrimoire.Soundness.PartAgrees MojoGrimoire.Soundness.FrameAgrees (fingerprint := "18259714545096317237")
For each part still observable by the continuation, a variable has a binding of its declared type. Each owned local has its own allocated root cell. A definitely initialized part holds a complete value of its checked type. An owned part that cannot hold a value on any path is blank. An alias borrows a target and records no owned parts of its own. After a branch, a part may have been initialized on only one path.
:::

:::readable MojoGrimoire.Soundness.FrameAgrees.empty MojoGrimoire.Soundness.FrameAgrees.read (fingerprint := "15061334480245848337")
An empty frame satisfies the relation on entry. A read of a definitely initialized live part resolves to a slot holding a value of its type.
:::
