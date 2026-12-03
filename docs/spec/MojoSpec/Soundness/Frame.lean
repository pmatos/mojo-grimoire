import VersoManual
import MojoGrimoire.Soundness.Frame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checker frames and store slots" =>

:::moduleDocs (fingerprint := "7475174545503148816")
:::

:::readable MojoGrimoire.Soundness.ValueAt (fingerprint := "17707899744951322184")
A complete value has its declared core type. Struct values match the declared field names in order and the type of each field. Lists and arrays contain elements of their element type, and an array also has its declared length.
:::

:::readable MojoGrimoire.Soundness.slotAt (fingerprint := "11608833013859274078")
Following a binding through its store location, its reference path and the field path locates a slot. The slot may contain a blank.
:::

:::readable MojoGrimoire.Soundness.PartAgrees MojoGrimoire.Soundness.FrameAgrees (fingerprint := "11678771893714741032")
For each part still observable by the continuation, a variable has a binding of its declared type. A definitely initialized part holds a complete value of its checked type. A part that cannot hold a value on any path is blank. After a branch, a part may have been initialized on only one path.
:::

:::readable MojoGrimoire.Soundness.FrameAgrees.empty MojoGrimoire.Soundness.FrameAgrees.read (fingerprint := "15061334480245848337")
An empty frame satisfies the relation on entry. A read of a definitely initialized live part resolves to a slot holding a value of its type.
:::
