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

MojoGrimoire.Check.unmodelledCodepointMembers 5361777004327817619

MojoGrimoire.Check.codepointMembers 18193598992892934484

MojoGrimoire.Check.boundCodepointMember 15833475406938723858
```
