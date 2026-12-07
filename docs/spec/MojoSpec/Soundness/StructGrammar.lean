import VersoManual
import MojoGrimoire.Soundness.StructGrammar
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Field reads by their parts" =>

:::moduleDocs (fingerprint := "5770831037806036760")
:::

A field read names the variable it starts from and the fields it goes through. Its place has the steps of its fields, and its type by the struct declarations is the one its path of fields leads to.

:::readable MojoGrimoire.Soundness.fieldSteps_of_root MojoGrimoire.Soundness.typeOfPath_of_pathTy (fingerprint := "1139380875626127119")
A place that starts from a variable through fields has the steps of those fields, and the type a place of fields has by its declarations is the type its path leads to.
:::

:::readable MojoGrimoire.Soundness.fieldRead_parts (fingerprint := "2118755020478601808")
A field read is a place of at least one field, whose variable is a struct parameter, whose type by the struct declarations is `Int` or `Bool`, and that is no variable.
:::
