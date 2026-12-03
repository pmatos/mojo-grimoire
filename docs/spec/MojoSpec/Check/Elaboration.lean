import VersoManual
import MojoGrimoire.Check.Elaboration
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking source and explicit code" =>

:::moduleDocs (fingerprint := "12419715770975832776")
:::

:::readable MojoGrimoire.Check.checkSource MojoGrimoire.Check.checkSource_eq (fingerprint := "15627211701300228030")
The source entry runs the executable checker. On success it returns the exact elaboration used by instantiation. Every rejection has the source checker's original location and error.
:::

:::readable MojoGrimoire.Check.checkElaborated (fingerprint := "15979225364423328429")
The explicit entry runs the type and flow checks on its input and builds the instantiation view from those same terms. An inserted destruction statement is therefore present during type and flow checking. Rechecking makes no further call to the elaborator.
:::

:::readable MojoGrimoire.Check.destructorOf_elabProgram MojoGrimoire.Check.synthesizedDestructors_elabProgram (fingerprint := "12263408716934805655")
Elaborating bodies preserves destructor selection for every type. A struct keeps the same name, fields, and presence of an explicitly declared destructor. The synthesized bodies therefore preserve every field destructor call in the same order.
:::

:::readable MojoGrimoire.Check.checkInstBodies_elaborateSource (fingerprint := "3235830218220014768")
The complete instantiation tier of a source program agrees with instantiation of its explicit result. The equality holds for all sources and both index modes, for successes as well as located rejections.
:::

:::readable MojoGrimoire.Check.checkElaborated_of_fixed (fingerprint := "13964070617204807112")
For a source program that elaboration leaves identical, its explicit recheck and source verdict agree, including the location and error of a rejection.
:::
