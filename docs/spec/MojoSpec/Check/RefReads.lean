import VersoManual
import MojoGrimoire.Check.RefReads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reads through a reference variable" =>

:::moduleDocs
:::

A valid read of a variable bound with `ref` gives the variable's declared type and leaves the validation state unchanged. This holds both for reads by reference and for reads that make an implicit copy.

:::readable MojoGrimoire.Check.RefFacts.readVar_ty
A valid read of a variable in scope gives the variable's declared type and leaves the validation state unchanged.
:::

:::readable MojoGrimoire.Check.RefFacts.checkedAliasVar
In reachable code, during ownership validation, a read of a variable bound with `ref` requires the reference to remain valid and each of its origins to be in scope and initialized. The read gives the variable's declared type and leaves the validation state unchanged.
:::

```pins
MojoGrimoire.Check.RefFacts.readVar_ty 12464029897306652352

MojoGrimoire.Check.RefFacts.checkedAliasVar 9683887252430860326
```
