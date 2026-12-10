import VersoManual
import MojoGrimoire.Check.ElaborationSignatureValidity
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameter types in accepted programs" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.range_of_get MojoGrimoire.Check.TempPrefixPreservation.schedule_fun MojoGrimoire.Check.TempPrefixPreservation.default_method MojoGrimoire.Check.TempPrefixPreservation.schedule_method
Every declared function and method occupies a position in the effective order of declarations. This holds both for a complete recorded order and for the default order used when metadata is incomplete or malformed.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.accepts_bind MojoGrimoire.Check.TempPrefixPreservation.body_signature MojoGrimoire.Check.TempPrefixPreservation.free_action MojoGrimoire.Check.TempPrefixPreservation.method_action MojoGrimoire.Check.TempPrefixPreservation.accepted_actions
A valid program passes its ownership rules at the end of each scheduled body. A successful body check also requires a valid signature.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.accepted_free MojoGrimoire.Check.TempPrefixPreservation.accepted_method MojoGrimoire.Check.TempPrefixPreservation.paramStep MojoGrimoire.Check.TempPrefixPreservation.signature_types
Every parameter of every declared free function and method has a valid type in an accepted program, including declarations that execution never reaches.
:::

```pins
MojoGrimoire.Check.TempPrefixPreservation.range_of_get 12809617940649772646

MojoGrimoire.Check.TempPrefixPreservation.schedule_fun 12014765543807413388

MojoGrimoire.Check.TempPrefixPreservation.default_method 12102287709327863893

MojoGrimoire.Check.TempPrefixPreservation.schedule_method 4079912849474133202

MojoGrimoire.Check.TempPrefixPreservation.accepts_bind 7340281161434793481

MojoGrimoire.Check.TempPrefixPreservation.body_signature 7693652086668672461

MojoGrimoire.Check.TempPrefixPreservation.free_action 8631388766166998517

MojoGrimoire.Check.TempPrefixPreservation.method_action 17985390191196385877

MojoGrimoire.Check.TempPrefixPreservation.accepted_actions 13370711875389562284

MojoGrimoire.Check.TempPrefixPreservation.accepted_free 12516001689302706752

MojoGrimoire.Check.TempPrefixPreservation.accepted_method 18157443149179445054

MojoGrimoire.Check.TempPrefixPreservation.paramStep 9787228627914858283

MojoGrimoire.Check.TempPrefixPreservation.signature_types 17811402917042683600
```
