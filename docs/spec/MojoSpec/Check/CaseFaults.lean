import VersoManual
import MojoGrimoire.Check.CaseFaults
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The errors of patterns and cases" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.CaseFault.error
*Definition: the errors of patterns and cases.* A pattern that is none or fits
no value of the type is `invalidPattern`, a case or a field that the type lacks
`unknownAttribute`, a value written for the type of a pattern `valueAsType`, and an
unknown name there `invalidType`. A case with no type is `caseWithoutType`, and a
reference to a new value used by value `escapingReference`.
:::

```pins
MojoGrimoire.Core.CaseFault.error 16421899882076073151
```
