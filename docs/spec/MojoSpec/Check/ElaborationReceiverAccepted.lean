import VersoManual
import MojoGrimoire.Check.ElaborationReceiverAccepted
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Structs of an accepted program" =>

:::moduleDocs (fingerprint := "15643692261460640003")
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.Resolved MojoGrimoire.Check.ReceiverPreservation.forIn_inv MojoGrimoire.Check.ReceiverPreservation.bind_ok MojoGrimoire.Check.ReceiverPreservation.resolve_grows MojoGrimoire.Check.ReceiverPreservation.resolveReached_grows MojoGrimoire.Check.ReceiverPreservation.resolveParams_grows MojoGrimoire.Check.ReceiverPreservation.resolveSignature_grows (fingerprint := "11986159390480745880")
Resolving a struct declaration checks its fields before it records the struct as resolved, so every struct recorded as resolved has fields that pass their checks. Resolution only adds structs to the record. The struct that a signature reaches, the structs that a list of parameters reaches, and then those of a function's signature, resolve only more.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.forIn_marks MojoGrimoire.Check.ReceiverPreservation.TypesAcc MojoGrimoire.Check.ReceiverPreservation.types_fields (fingerprint := "8492211569206434847")
The traversal of declarations resolves every struct that it visits, so each visited struct's name finds a struct whose fields pass their checks.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.schedule_struct MojoGrimoire.Check.ReceiverPreservation.find_unique MojoGrimoire.Check.ReceiverPreservation.accepted_types MojoGrimoire.Check.ReceiverPreservation.accepted_struct (fingerprint := "8458636076227128284")
Every struct of a program is visited, whether its recorded declaration order is complete or the default is used. In a valid program the names of structs are distinct, so a struct's name finds that struct, and its fields have distinct names.
:::
