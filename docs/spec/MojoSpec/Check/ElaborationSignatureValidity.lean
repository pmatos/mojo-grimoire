import VersoManual
import MojoGrimoire.Check.ElaborationSignatureValidity
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameter types in accepted programs" =>

:::moduleDocs (fingerprint := "8823941929050516828")
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.range_of_get MojoGrimoire.Check.TempPrefixPreservation.schedule_fun MojoGrimoire.Check.TempPrefixPreservation.default_method MojoGrimoire.Check.TempPrefixPreservation.schedule_method (fingerprint := "16070561623567746998")
Every declared function and method occupies a position in the effective order of declarations. This holds both for a complete recorded order and for the default order used when metadata is incomplete or malformed.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.accepts_bind MojoGrimoire.Check.TempPrefixPreservation.body_signature MojoGrimoire.Check.TempPrefixPreservation.free_action MojoGrimoire.Check.TempPrefixPreservation.method_action MojoGrimoire.Check.TempPrefixPreservation.accepted_actions (fingerprint := "15519944098124164448")
A valid program passes its ownership rules at the end of each scheduled body. A successful body check also requires a valid signature.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.accepted_free MojoGrimoire.Check.TempPrefixPreservation.accepted_method MojoGrimoire.Check.TempPrefixPreservation.paramStep MojoGrimoire.Check.TempPrefixPreservation.signature_types (fingerprint := "7630057710793874598")
Every parameter of every declared free function and method has a valid type in an accepted program, including declarations that execution never reaches.
:::
