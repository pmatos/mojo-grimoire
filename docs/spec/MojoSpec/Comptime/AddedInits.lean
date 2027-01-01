import VersoManual
import MojoGrimoire.Comptime.AddedInits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The initializers of an instance: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.isMadeInit MojoGrimoire.Comptime.ownTag MojoGrimoire.Comptime.instanceTag MojoGrimoire.Comptime.taggedInit MojoGrimoire.Comptime.taggedMarkers MojoGrimoire.Comptime.taggedCall MojoGrimoire.Comptime.isAddedInit
*Definition: one initializer for each set of values.* Each set of values for the
parameters in brackets of an initializer gives an initializer of its own. In the
program without compile-time code all of them have the name `__init__`, so each has
one more parameter whose name no program can write. A call gives an argument of
that name, so it runs this initializer and no other.
:::

:::readable MojoGrimoire.Comptime.writtenInits MojoGrimoire.Comptime.withWrittenInits MojoGrimoire.Comptime.initSignatures MojoGrimoire.Comptime.withPlainInits
*Definition: the initializers of a struct as declared.* They keep their order.
Those without parameters in brackets are in every value of the struct's own
parameters. The others are there once something calls them.
:::

:::readable MojoGrimoire.Comptime.openInits MojoGrimoire.Comptime.tellOpenInits
*Definition: conversions by an initializer with brackets.* One with a single type parameter
converts every type with the traits of this parameter, when the argument is of that type itself
and there is no `where` clause. What any other one converts, only a call of it tells.
:::

:::readable MojoGrimoire.Comptime.tellStarredInits
*Rule: an initializer with a `*`, called from above its struct.* A declaration that stands before the struct sees
which parameters of the initializer are given by name only, and so which one of several it calls.
:::

:::readable MojoGrimoire.Comptime.setStruct MojoGrimoire.Comptime.countedKey MojoGrimoire.Comptime.taggedKey MojoGrimoire.Comptime.declaredKeys MojoGrimoire.Comptime.addInit
*Definition: adding an initializer.* An added initializer stands before the last one,
so the others keep their places. The default values, markers and decorators of the
last one follow it.
:::

```pins
MojoGrimoire.Comptime.isMadeInit 15987479498309897805

MojoGrimoire.Comptime.ownTag 9499611707087283524

MojoGrimoire.Comptime.instanceTag 10929738643829268344

MojoGrimoire.Comptime.taggedInit 11701606469667677688

MojoGrimoire.Comptime.taggedMarkers 4733187244690364638

MojoGrimoire.Comptime.taggedCall 13836323853099741747

MojoGrimoire.Comptime.isAddedInit 11110247702474598522

MojoGrimoire.Comptime.writtenInits 1356936073691854324

MojoGrimoire.Comptime.withWrittenInits 1508194159048411281

MojoGrimoire.Comptime.initSignatures 1067140998725277701

MojoGrimoire.Comptime.withPlainInits 9905533148131168160

MojoGrimoire.Comptime.openInits 17222593866084506367

MojoGrimoire.Comptime.tellOpenInits 3729267843330228701

MojoGrimoire.Comptime.tellStarredInits 16754716260653032287

MojoGrimoire.Comptime.setStruct 13829556814565452560

MojoGrimoire.Comptime.countedKey 8834107671585819588

MojoGrimoire.Comptime.taggedKey 2023469469908342097

MojoGrimoire.Comptime.declaredKeys 10011847455284485383

MojoGrimoire.Comptime.addInit 7633019066662543444
```
