import VersoManual
import MojoGrimoire.Soundness.Source
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Soundness of accepted source programs" =>

:::moduleDocs (fingerprint := "3955492738194067842")
:::

Source soundness relates validation of the written program to execution after its implicit operations have been made explicit.

:::readable MojoGrimoire.Soundness.SoundOnSource MojoGrimoire.Soundness.SourceSoundness (fingerprint := "16014245547698756614")
Every valid source program, with its implicit operations made explicit once, must finish or report an allowed budget or bounds error for every amount of fuel. A stuck or rejected outcome violates soundness. A fragment restricts this obligation to a stated source grammar. The full-language obligation covers every source program.
:::

:::readable MojoGrimoire.Soundness.soundOnSource_iff (fingerprint := "18147465907035467543")
Pairing the program with a witness that it has source syntax gives the same obligation as requiring source syntax in the fragment itself. In both formulations, the source program is validated and then executed with its implicit operations made explicit once.
:::
