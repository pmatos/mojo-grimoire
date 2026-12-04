import VersoManual
import MojoGrimoire.Soundness.ScalarEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar source programs" =>

:::moduleDocs (fingerprint := "14377318367545800801")
:::

A scalar source program has no implicit ownership operations to insert into its expressions or blocks.

:::readable MojoGrimoire.Soundness.declared_scalar_source MojoGrimoire.Soundness.declaredBlock_scalar_source (fingerprint := "15200753085426990092")
An integer or Boolean declaration with a source name needs no destructor-owned slot. This holds throughout nested branches and loops.
:::

:::readable MojoGrimoire.Soundness.sourceBlock_of_fun (fingerprint := "11475854741431342073")
The body of every function of a source program is a source block.
:::

:::readable MojoGrimoire.Soundness.elabProgram_scalar_source (fingerprint := "11057974265220763724")
Making implicit operations explicit in a source program of scalar functions preserves its entire syntax. This holds for every recorded declaration order and does not require the program to pass validation.
:::
