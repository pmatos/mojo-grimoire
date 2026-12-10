import VersoManual
import MojoGrimoire.Soundness.Source
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Soundness of accepted source programs" =>

:::moduleDocs
:::

Source soundness relates validation of the written program to execution after its implicit operations have been made explicit.

:::readable MojoGrimoire.Soundness.SoundOnSource MojoGrimoire.Soundness.SourceSoundness
Every valid source program, with its implicit operations made explicit once, must finish or report an allowed budget or bounds error for every amount of fuel. A stuck or rejected outcome violates soundness. A fragment restricts this obligation to a stated source grammar. The full-language obligation covers every source program.
:::

:::readable MojoGrimoire.Soundness.soundOnSource_iff
Pairing the program with a witness that it has source syntax gives the same obligation as requiring source syntax in the fragment itself. In both formulations, the source program is validated and then executed with its implicit operations made explicit once.
:::

```pins
MojoGrimoire.Soundness.SoundOnSource 3163782816132740608

MojoGrimoire.Soundness.SourceSoundness 5227419900082224669

MojoGrimoire.Soundness.soundOnSource_iff 18147465907035467543
```
