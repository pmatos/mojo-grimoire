import VersoManual
import MojoGrimoire.Check.ElaborationValidation
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "From valid bodies to a valid explicit program" =>

:::moduleDocs (fingerprint := "8050973428373656502")
:::

:::readable MojoGrimoire.Check.ValidationPreservation.BodyPasses MojoGrimoire.Check.ValidationPreservation.tiers_iff MojoGrimoire.Check.ValidationPreservation.checks_iff (fingerprint := "15162601529778281919")
Each selected index policy requires type and ownership validation to succeed along with destructor instantiation. The ordinary policy always applies. Indexed calls select the strict policy, and certain conditions also require the rules for folded values.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.recheck_iff (fingerprint := "6371606468340429377")
Consider an accepted source program whose two forms select the same index and folding policies. Its destructor instantiations already succeed on its explicit bodies. Validity of the explicit program is then equivalent to successful type and ownership validation under the selected policies, with the extra folded-condition rules when required.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.checkElaborated_of_bodies (fingerprint := "12062893506878095844")
Suppose each relevant valid function, initializer, method and destructor remains valid with ownership made explicit. Its type result must also retain the same missing return, when present. Given agreement of the folding and index policies, these body facts suffice for every accepted source program to pass validation directly on the form containing the inserted destructions.
:::
