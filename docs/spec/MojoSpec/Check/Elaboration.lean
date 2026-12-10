import VersoManual
import MojoGrimoire.Check.Elaboration
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking source and explicit code" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.checkSource MojoGrimoire.Check.checkSource_eq
An accepted source program yields the form with ownership made explicit that was used for instantiation. Rejection retains the original location and error.
:::

:::readable MojoGrimoire.Check.checkElaborated
Validation of an explicit program uses its supplied terms for typing, ownership and instantiation. Every inserted destruction participates in the type and ownership rules.
:::

:::readable MojoGrimoire.Check.destructorOf_elabProgram MojoGrimoire.Check.synthesizedDestructors_elabProgram
Making ownership explicit preserves destructor selection for every type. A struct keeps its name, fields and explicitly declared destructor, if present. Its synthesized destructor calls the same field destructors in the same order.
:::

:::readable MojoGrimoire.Check.checkInstBodies_elaborateSource
Instantiation gives the same verdict for a source program and its explicit form in both index modes, including the location of every rejection.
:::

:::readable MojoGrimoire.Check.checkElaborated_of_fixed
If making ownership explicit leaves a program identical, the full verdict of its explicit form agrees with the verdict of its source, including the location and error of a rejection.
:::

```pins
MojoGrimoire.Check.checkSource 11326222326407091617

MojoGrimoire.Check.checkSource_eq 675990494247098976

MojoGrimoire.Check.checkElaborated 15979225364423328429

MojoGrimoire.Check.destructorOf_elabProgram 12038320931965133889

MojoGrimoire.Check.synthesizedDestructors_elabProgram 14651590491990553217

MojoGrimoire.Check.checkInstBodies_elaborateSource 3235830218220014768

MojoGrimoire.Check.checkElaborated_of_fixed 13964070617204807112
```
