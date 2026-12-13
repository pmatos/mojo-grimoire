import VersoManual
import MojoGrimoire.Check.ElaborationReceiverAccepted
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Structs of an accepted program" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.Resolved MojoGrimoire.Check.ReceiverPreservation.forIn_inv MojoGrimoire.Check.ReceiverPreservation.bind_ok MojoGrimoire.Check.ReceiverPreservation.resolve_grows MojoGrimoire.Check.ReceiverPreservation.resolveReached_grows MojoGrimoire.Check.ReceiverPreservation.resolveParams_grows MojoGrimoire.Check.ReceiverPreservation.resolveSignature_grows
After a successful resolution every struct recorded as started has fields that pass their checks. This holds both for structs reached through initializer parameters and for those reached through fields. A repeated fieldwise initializer fails resolution after the fields have resolved the structs they reach. Successful resolution only adds structs to the record. The struct that a signature reaches, the structs that a list of parameters reaches, and then those of a function's signature, resolve only more.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.forIn_marks MojoGrimoire.Check.ReceiverPreservation.TypesAcc MojoGrimoire.Check.ReceiverPreservation.types_fields
The traversal of declarations resolves every struct that it visits, so each visited struct's name finds a struct whose fields pass their checks.
:::

:::readable MojoGrimoire.Check.ReceiverPreservation.schedule_struct MojoGrimoire.Check.ReceiverPreservation.find_unique MojoGrimoire.Check.ReceiverPreservation.accepted_types MojoGrimoire.Check.ReceiverPreservation.accepted_struct
Every struct of a program is visited, whether its recorded declaration order is complete or the default is used. In a valid program the names of structs are distinct, so a struct's name finds that struct, and its fields have distinct names.
:::

```pins
MojoGrimoire.Check.ReceiverPreservation.Resolved 14554846676374486308

MojoGrimoire.Check.ReceiverPreservation.forIn_inv 1675224344894615870

MojoGrimoire.Check.ReceiverPreservation.bind_ok 17647912058474426905

MojoGrimoire.Check.ReceiverPreservation.resolve_grows 3544098401286743839

MojoGrimoire.Check.ReceiverPreservation.forIn_marks 17844406230813801984

MojoGrimoire.Check.ReceiverPreservation.TypesAcc 471359902624729950

MojoGrimoire.Check.ReceiverPreservation.types_fields 15900075753716738534

MojoGrimoire.Check.ReceiverPreservation.schedule_struct 13739865298581745562

MojoGrimoire.Check.ReceiverPreservation.find_unique 13133820511459212452

MojoGrimoire.Check.ReceiverPreservation.accepted_types 979744682414933875

MojoGrimoire.Check.ReceiverPreservation.accepted_struct 5079912987777561571

MojoGrimoire.Check.ReceiverPreservation.resolveReached_grows 14117194455770859812

MojoGrimoire.Check.ReceiverPreservation.resolveParams_grows 1678194722764359200

MojoGrimoire.Check.ReceiverPreservation.resolveSignature_grows 735559030459404395
```
