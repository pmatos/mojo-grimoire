import VersoManual
import MojoGrimoire.Check.ElaborationFlow
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Ownership validity in declaration order" =>

:::moduleDocs (fingerprint := "14184616062255075613")
:::

:::readable MojoGrimoire.Check.ValidationPreservation.Action MojoGrimoire.Check.ValidationPreservation.Accepts MojoGrimoire.Check.ValidationPreservation.FlowPreserves MojoGrimoire.Check.ValidationPreservation.FlowResults (fingerprint := "14824289611444541240")
An ownership-valid body meets the obligations at each lifetime end. Only a successful result is required in the two forms. Instantiation events may differ between the body as written and the body with explicit ownership.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.memberWitness MojoGrimoire.Check.ValidationPreservation.declarationWitness (fingerprint := "12431898668065055581")
Every scheduled body in the explicit program selects an original declaration with the same qualified name. This includes free functions and struct members and also holds for the default declaration order.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.list_steps MojoGrimoire.Check.ValidationPreservation.seq_success (fingerprint := "10493519185307073049")
A sequence succeeds when each step succeeds and allows the sequence to continue.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.missingStep MojoGrimoire.Check.ValidationPreservation.missing_eq (fingerprint := "9548966568642992936")
Every selected name must be absent from the list of missing returns. Names are considered in declaration order.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.errorsStep MojoGrimoire.Check.ValidationPreservation.errorsStep_success MojoGrimoire.Check.ValidationPreservation.errors_eq (fingerprint := "14050061051605611117")
Each body must satisfy its end-of-lifetime obligations. When destruction fails, an earlier invalid use can determine the reported error. Success requires these obligations in every scheduled body.
:::

:::readable MojoGrimoire.Check.ValidationPreservation.flow_iff MojoGrimoire.Check.ValidationPreservation.flow_of_bodies (fingerprint := "10136342248589933019")
Ownership validation succeeds exactly when the entry point exists, each scheduled declaration has its required returns, and each scheduled body meets its end-of-lifetime obligations. Thus successful ownership validation carries over when those body obligations hold with ownership made explicit and the missing-return list is the same.
:::
