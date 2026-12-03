import VersoManual
import MojoGrimoire.Soundness.ScalarEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar source programs" =>

:::moduleDocs (fingerprint := "6006572401211058900")
:::

A scalar source program has no implicit ownership operations to insert into its expressions or blocks.

:::readable MojoGrimoire.Soundness.declared_scalar_source MojoGrimoire.Soundness.declaredBlock_scalar_source (fingerprint := "15200753085426990092")
An integer or Boolean declaration with a source name needs no destructor-owned slot. This holds throughout nested branches and loops.
:::

:::readable MojoGrimoire.Soundness.elabProgram_scalar_source (fingerprint := "5953709330043669287")
Making implicit operations explicit in a scalar source main preserves its entire syntax. This holds for every recorded declaration order and does not require the program to pass validation.
:::
