import VersoManual
import MojoGrimoire.Check.ElaborationFoldedBodies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validation of folded conditions" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ValidationPreservation.LoweredBody MojoGrimoire.Check.ValidationPreservation.NamedFun MojoGrimoire.Check.ValidationPreservation.namedMember
Each explicit body corresponds to an actual source declaration. A destructor uses the ownership rules for its receiver fields. Other functions and members use the ownership rules for ordinary parameters and locals.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.namedMember_witness MojoGrimoire.Check.ValidationPreservation.sourceBodies_witness
Each body selected for folded conditions has a source counterpart at the same name. The correspondence includes initializers and destructors and requires no restriction on the recorded declaration order.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.foldStep MojoGrimoire.Check.ValidationPreservation.folded_iff MojoGrimoire.Check.ValidationPreservation.folded_of_bodies
The additional rules for folded conditions succeed on the program exactly when they succeed on every selected body. Preservation on those bodies is sufficient to preserve the additional validation of the whole program.
:::

```pins
MojoGrimoire.Check.ValidationPreservation.LoweredBody 6498006777992584374

MojoGrimoire.Check.ValidationPreservation.NamedFun 1880448714549717670

MojoGrimoire.Check.ValidationPreservation.namedMember 2870441951500559838

MojoGrimoire.Check.ValidationPreservation.namedMember_witness 17347749547962245965

MojoGrimoire.Check.ValidationPreservation.sourceBodies_witness 13368883573698642195

MojoGrimoire.Check.ValidationPreservation.foldStep 10821463364223101939

MojoGrimoire.Check.ValidationPreservation.folded_iff 16500488741036657387

MojoGrimoire.Check.ValidationPreservation.folded_of_bodies 17314327214951829049
```
