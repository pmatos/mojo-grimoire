import VersoManual
import MojoGrimoire.Check.CodepointMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members of a codepoint" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.unmodelledCodepointMembers MojoGrimoire.Check.codepointMembers MojoGrimoire.Check.boundCodepointMember
*Table: the methods of `Codepoint`.* Those of the first list are outside the subset. A
method named without a call is rejected: `ambiguousCall` when it has several
forms, and `unsupportedBoundMethod` otherwise.
:::

```pins

MojoGrimoire.Check.unmodelledCodepointMembers 10395221586250655117

MojoGrimoire.Check.codepointMembers 15973902801500197874

MojoGrimoire.Check.boundCodepointMember 15833475406938723858
```
