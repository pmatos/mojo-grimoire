import VersoManual
import MojoGrimoire.Elab.LiveLayers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Ordered live slots" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.LiveLayers.first MojoGrimoire.Elab.LiveLayers.member MojoGrimoire.Elab.LiveLayers.mark MojoGrimoire.Elab.LiveLayers.member_mark MojoGrimoire.Elab.LiveLayers.empty MojoGrimoire.Elab.LiveLayers.member_empty
*Definition.* Each use marks a place live and each definition can
cancel such a mark. At a given path, the most recent mark for the
exact place decides. Thus marking one element leaves the mark
of another element with the same path unchanged. An unmarked
place is absent.
:::

:::readable MojoGrimoire.Elab.LiveLayers.outside MojoGrimoire.Elab.LiveLayers.Marks MojoGrimoire.Elab.LiveLayers.Marks.outside_eq MojoGrimoire.Elab.LiveLayers.Marks.add
*Theorem.* Marks agree with a list when they give the same answer
for every place. Removing all marked places then gives the difference
with that list. Marking another group gives the membership of the
two groups together.
:::

:::readable MojoGrimoire.Elab.LiveLayers.Layers MojoGrimoire.Elab.LiveLayers.Layers.list MojoGrimoire.Elab.LiveLayers.Layers.read MojoGrimoire.Elab.LiveLayers.Layers.read_eq
*Definition.* A layer places its uses before the live slots of the
continuation, hiding older occurrences of both its uses and its
definitions. Hiding a group takes effect only after that group has
been read. If a group reads the same place twice, both occurrences
therefore survive together. Reading the layers with an initial set
of hidden places yields exactly the ordered list minus those places.
:::

:::readable MojoGrimoire.Elab.LiveLayers.Live MojoGrimoire.Elab.LiveLayers.Live.Correct MojoGrimoire.Elab.LiveLayers.Live.read MojoGrimoire.Elab.LiveLayers.Live.Correct.read_eq MojoGrimoire.Elab.LiveLayers.Live.step MojoGrimoire.Elab.LiveLayers.Live.Correct.step MojoGrimoire.Elab.LiveLayers.start MojoGrimoire.Elab.LiveLayers.start_correct
*Theorem.* A live list and its marks agree initially and after
adding each layer. Reading all the layers gives the original order
and multiplicities.
:::

```pins
MojoGrimoire.Elab.LiveLayers.first 2375104560473048452

MojoGrimoire.Elab.LiveLayers.member 6582609290280967294

MojoGrimoire.Elab.LiveLayers.mark 7804377360034025131

MojoGrimoire.Elab.LiveLayers.member_mark 18080032567736817314

MojoGrimoire.Elab.LiveLayers.empty 1826399763252169183

MojoGrimoire.Elab.LiveLayers.member_empty 9866631158536877943

MojoGrimoire.Elab.LiveLayers.outside 4295276189294609339

MojoGrimoire.Elab.LiveLayers.Marks 8997603169818852384

MojoGrimoire.Elab.LiveLayers.Marks.outside_eq 2537628756100331234

MojoGrimoire.Elab.LiveLayers.Marks.add 12823379004733332089

MojoGrimoire.Elab.LiveLayers.Layers 4276296237449623676

MojoGrimoire.Elab.LiveLayers.Layers.list 11142006723580646171

MojoGrimoire.Elab.LiveLayers.Layers.read 12080234653781477962

MojoGrimoire.Elab.LiveLayers.Layers.read_eq 7600861617281495924

MojoGrimoire.Elab.LiveLayers.Live 1815286098996200477

MojoGrimoire.Elab.LiveLayers.Live.Correct 15089871354681809982

MojoGrimoire.Elab.LiveLayers.Live.read 8217296334518187499

MojoGrimoire.Elab.LiveLayers.Live.Correct.read_eq 7877654137778240433

MojoGrimoire.Elab.LiveLayers.Live.step 10113425320363870974

MojoGrimoire.Elab.LiveLayers.Live.Correct.step 14934644424216169593

MojoGrimoire.Elab.LiveLayers.start 1257148370386696182

MojoGrimoire.Elab.LiveLayers.start_correct 8350288791643549888
```
