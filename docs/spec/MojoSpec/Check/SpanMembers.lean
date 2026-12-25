import VersoManual
import MojoGrimoire.Check.SpanMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members of a view of a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.onView MojoGrimoire.Check.spanHasMember MojoGrimoire.Check.unmodelledSpanMembers MojoGrimoire.Check.spanValueMembers MojoGrimoire.Check.overloadedSpanMembers
*Table: the members of `StringSpan`.* A view has the operations of a `String` that only
read it, also those that give an iterator over it. It cannot be appended to.
:::

:::readable MojoGrimoire.Check.boundSpanMember MojoGrimoire.Check.spanMemberOutside
*Rule: a method as a value.* A method named without a call is
`unsupportedBoundMethod` when it has one form and `ambiguousCall` when it has several.
A name that the view lacks is `unknownAttribute`.
:::

```pins

MojoGrimoire.Check.onView 16116311156725511309

MojoGrimoire.Check.spanHasMember 16862158172511263789

MojoGrimoire.Check.unmodelledSpanMembers 3735525346577660396

MojoGrimoire.Check.spanValueMembers 10872043637785770160

MojoGrimoire.Check.overloadedSpanMembers 9537744531430973939

MojoGrimoire.Check.boundSpanMember 1185485815832283481

MojoGrimoire.Check.spanMemberOutside 7337033399001449088
```
