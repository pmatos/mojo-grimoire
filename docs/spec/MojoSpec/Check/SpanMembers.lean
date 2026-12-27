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
read it, also those that give an iterator over it or write it with a writer. It cannot be appended to.
:::

:::readable MojoGrimoire.Check.boundSpanMember MojoGrimoire.Check.lackedSpanMethod MojoGrimoire.Check.spanMemberOutside
*Rule: a method as a value.* A method named without a call is
`unsupportedBoundMethod` when it has one form and `ambiguousCall` when it has several.
A name that the view lacks is `unknownAttribute`, also in a call. The method `__len__` is
`ambiguousStringLength`, named or called, and a call of it with an argument is `arityMismatch`.
:::

```pins

MojoGrimoire.Check.onView 10888241671153940389

MojoGrimoire.Check.spanHasMember 3349469890357682924

MojoGrimoire.Check.unmodelledSpanMembers 3735525346577660396

MojoGrimoire.Check.spanValueMembers 10872043637785770160

MojoGrimoire.Check.overloadedSpanMembers 9537744531430973939

MojoGrimoire.Check.boundSpanMember 7961187009231775564

MojoGrimoire.Check.spanMemberOutside 5341697956739946103

MojoGrimoire.Check.lackedSpanMethod 10784483769880025778
```
