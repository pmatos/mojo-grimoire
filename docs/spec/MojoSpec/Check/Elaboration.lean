import VersoManual
import MojoGrimoire.Check.Elaboration
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking source and explicit code" =>

:::moduleDocs (fingerprint := "12419715770975832776")
:::

:::readable MojoGrimoire.Check.checkSource MojoGrimoire.Check.checkSource_eq (fingerprint := "15627211701300228030")
An accepted source program yields the form with ownership made explicit that was used for instantiation. Rejection retains the original location and error.
:::

:::readable MojoGrimoire.Check.checkElaborated (fingerprint := "15979225364423328429")
Validation of an explicit program uses its supplied terms for typing, ownership and instantiation. Every inserted destruction participates in the type and ownership rules.
:::

:::readable MojoGrimoire.Check.destructorOf_elabProgram MojoGrimoire.Check.synthesizedDestructors_elabProgram (fingerprint := "12263408716934805655")
Making ownership explicit preserves destructor selection for every type. A struct keeps its name, fields and explicitly declared destructor, if present. Its synthesized destructor calls the same field destructors in the same order.
:::

:::readable MojoGrimoire.Check.checkInstBodies_elaborateSource (fingerprint := "3235830218220014768")
Instantiation gives the same verdict for a source program and its explicit form in both index modes, including the location of every rejection.
:::

:::readable MojoGrimoire.Check.checkElaborated_of_fixed (fingerprint := "13964070617204807112")
If making ownership explicit leaves a program identical, the full verdict of its explicit form agrees with the verdict of its source, including the location and error of a rejection.
:::
