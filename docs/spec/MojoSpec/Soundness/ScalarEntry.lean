import VersoManual
import MojoGrimoire.Soundness.ScalarEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Source programs of the fragment" =>

:::moduleDocs (fingerprint := "9773365371267126015")
:::

A source program of the fragment of list locals has no implicit ownership operations to insert into its expressions or blocks.

:::readable MojoGrimoire.Soundness.declared_list_source MojoGrimoire.Soundness.declaredBlock_list_source (fingerprint := "17263229514378472028")
A declaration of the fragment with a source name, of an integer, a Boolean or a list of either, needs no destructor-owned slot. This holds throughout nested branches and loops.
:::

:::readable MojoGrimoire.Soundness.sourceBlock_of_fun (fingerprint := "11475854741431342073")
The body of every function of a source program is a source block.
:::

:::readable MojoGrimoire.Soundness.elabProgram_list_source (fingerprint := "4454834774030713682")
Making implicit operations explicit in a source program of the fragment preserves its entire syntax. This holds for every recorded declaration order and does not require the program to pass validation.
:::
