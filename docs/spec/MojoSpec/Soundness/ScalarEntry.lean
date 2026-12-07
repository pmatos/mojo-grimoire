import VersoManual
import MojoGrimoire.Soundness.ScalarEntry
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Source programs of the fragment" =>

:::moduleDocs (fingerprint := "16872832749949450620")
:::

A source program of the fragment of struct parameters has no implicit ownership operations to insert into its expressions or blocks.

:::readable MojoGrimoire.Soundness.declared_struct_source MojoGrimoire.Soundness.declaredBlock_struct_source (fingerprint := "4748523469838548735")
A declaration of the fragment with a source name, of an integer, a Boolean or a list of either, needs no destructor-owned slot. This holds throughout nested branches and loops.
:::

:::readable MojoGrimoire.Soundness.sourceBlock_of_fun (fingerprint := "11475854741431342073")
The body of every function of a source program is a source block.
:::

:::readable MojoGrimoire.Soundness.elabProgram_struct_source (fingerprint := "211165966101871670")
Making implicit operations explicit in a source program of the fragment preserves its entire syntax. This holds for every recorded declaration order and does not require the program to pass validation.
:::
