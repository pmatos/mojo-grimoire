import VersoManual
import MojoGrimoire.Soundness.StructCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The temporaries of a call" =>

:::moduleDocs
:::

A construction passed to a struct parameter is built into a cell of its own, a temporary, which the call binds to the parameter and destroys once the callee returns. The temporaries of a call are new cells, distinct and allocated past every cell of the caller, and each holds a whole value of its parameter's type until the callee returns. Destroying them changes no cell of the caller.

:::readable MojoGrimoire.Soundness.madeLoc MojoGrimoire.Soundness.TempsWhole MojoGrimoire.Soundness.dropTemps
*Definition: a temporary of a call.* The cell an evaluated argument was made in, if it is a temporary. The temporaries hold whole values of the types of their parameters, and dropping them destroys each, in turn.
:::

:::readable MojoGrimoire.Soundness.temp_mem_tempLocs MojoGrimoire.Soundness.tempLocs_inj MojoGrimoire.Soundness.NoPendingTemp
The cells of the temporaries of the arguments are those the arguments were made in, each the cell of one argument, and an argument whose evaluation made no temporary leaves none to drop.
:::

:::readable MojoGrimoire.Soundness.madeBy_temps MojoGrimoire.Soundness.callEnd_temps
The values a call made for its arguments are its temporaries, and the end of a call, which destroys them, keeps every cell of the caller, the cells passed `mut` included, and leaves the store no smaller. A call whose arguments include no temporary of an element of an `Int` writes nothing back first; one whose argument is such a temporary writes it back instead of destroying it.
:::

:::readable MojoGrimoire.Soundness.PendingLoads.noPendingTemp
An argument ready to load has no temporary or literal left to fill. A struct temporary passed by reference is already present.
:::

```pins
MojoGrimoire.Soundness.madeLoc 2690276920169253178

MojoGrimoire.Soundness.TempsWhole 10889286004126110125

MojoGrimoire.Soundness.dropTemps 13389836601982515068

MojoGrimoire.Soundness.temp_mem_tempLocs 7500334538265700659

MojoGrimoire.Soundness.tempLocs_inj 14273985576500778269

MojoGrimoire.Soundness.NoPendingTemp 2539118673238928589

MojoGrimoire.Soundness.madeBy_temps 9760556656619697617

MojoGrimoire.Soundness.callEnd_temps 8557344173118720416

MojoGrimoire.Soundness.PendingLoads.noPendingTemp 8324381233331599221
```
