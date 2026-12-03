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
For every accepted source program, elaborating once and running the result at any fuel must finish or report an allowed resource or bounds error. A stuck or rejected outcome violates soundness. A fragment uses the same statement with a restriction on source syntax. The full-language proposition admits every source program.
:::

:::readable MojoGrimoire.Soundness.soundOnSource_iff (fingerprint := "18147465907035467543")
Pairing the program with a witness that it has source syntax gives the same obligation as requiring source syntax in the fragment itself. In both formulations, the input program is validated and its one elaboration is run.
:::
