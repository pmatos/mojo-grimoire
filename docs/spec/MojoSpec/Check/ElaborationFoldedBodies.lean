import VersoManual
import MojoGrimoire.Check.ElaborationFoldedBodies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validation of folded conditions" =>

:::moduleDocs (fingerprint := "9452926061959170226")
:::

:::readable MojoGrimoire.Check.ValidationPreservation.LoweredBody MojoGrimoire.Check.ValidationPreservation.NamedFun MojoGrimoire.Check.ValidationPreservation.namedMember (fingerprint := "8714216692681483282")
Each explicit body corresponds to an actual source declaration. A destructor uses the ownership rules for its receiver fields. Other functions and members use the ownership rules for ordinary parameters and locals.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.namedMember_witness MojoGrimoire.Check.ValidationPreservation.sourceBodies_witness (fingerprint := "17956207445123787473")
Each body selected for folded conditions has a source counterpart at the same name. The correspondence includes initializers and destructors and requires no restriction on the recorded declaration order.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.foldStep MojoGrimoire.Check.ValidationPreservation.folded_iff MojoGrimoire.Check.ValidationPreservation.folded_of_bodies (fingerprint := "9534573728329269401")
The additional rules for folded conditions succeed on the program exactly when they succeed on every selected body. Preservation on those bodies is sufficient to preserve the additional validation of the whole program.
:::
