import VersoManual
import MojoGrimoire.Check.ElaborationFlow
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Ownership validity in declaration order" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ValidationPreservation.Action MojoGrimoire.Check.ValidationPreservation.Accepts MojoGrimoire.Check.ValidationPreservation.FlowPreserves MojoGrimoire.Check.ValidationPreservation.FlowResults
An ownership-valid body meets the obligations at each lifetime end. Only a successful result is required in the two forms. Instantiation events may differ between the body as written and the body with explicit ownership.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.memberWitness MojoGrimoire.Check.ValidationPreservation.declarationWitness
Every scheduled body in the explicit program selects an original declaration with the same qualified name. This includes free functions and struct members and also holds for the default declaration order.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.list_steps MojoGrimoire.Check.ValidationPreservation.seq_success
A sequence succeeds when each step succeeds and allows the sequence to continue.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.missingStep MojoGrimoire.Check.ValidationPreservation.missing_eq
Every selected name must be absent from the list of missing returns. Names are considered in declaration order.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.errorsStep MojoGrimoire.Check.ValidationPreservation.errorsStep_success MojoGrimoire.Check.ValidationPreservation.errors_eq
Each body must satisfy its end-of-lifetime obligations. When destruction fails, an earlier invalid use can determine the reported error. Success requires these obligations in every scheduled body.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.flow_iff MojoGrimoire.Check.ValidationPreservation.flow_of_bodies
Ownership validation succeeds exactly when the entry point exists, each scheduled declaration has its required returns, and each scheduled body meets its end-of-lifetime obligations. Thus successful ownership validation carries over when those body obligations hold with ownership made explicit and the missing-return list is the same.
:::

```pins
MojoGrimoire.Check.ValidationPreservation.Action 15008000767356348880

MojoGrimoire.Check.ValidationPreservation.Accepts 5292955505598246441

MojoGrimoire.Check.ValidationPreservation.FlowPreserves 7450750488040600604

MojoGrimoire.Check.ValidationPreservation.FlowResults 12335166323282002690

MojoGrimoire.Check.ValidationPreservation.memberWitness 8656868565664689224

MojoGrimoire.Check.ValidationPreservation.declarationWitness 16218325696349153246

MojoGrimoire.Check.ValidationPreservation.list_steps 3209946832356031028

MojoGrimoire.Check.ValidationPreservation.seq_success 396059855418702270

MojoGrimoire.Check.ValidationPreservation.missingStep 13889871685255004709

MojoGrimoire.Check.ValidationPreservation.missing_eq 2151802487324052210

MojoGrimoire.Check.ValidationPreservation.errorsStep 15347093304572388987

MojoGrimoire.Check.ValidationPreservation.errorsStep_success 15222322110256075765

MojoGrimoire.Check.ValidationPreservation.errors_eq 6683268288561266230

MojoGrimoire.Check.ValidationPreservation.flow_iff 12469509680785051281

MojoGrimoire.Check.ValidationPreservation.flow_of_bodies 10263581929993839917
```
