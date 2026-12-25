import VersoManual
import MojoGrimoire.Parse.MemberOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members beside operators and in calls" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isUntypedMember MojoGrimoire.Parse.isUntypedFault
*Definition: members with no type.* `.c` and `.c(…)` have no type before the point.
Where none is expected of them either, they are an error, `caseWithoutType`.
:::

:::readable MojoGrimoire.Parse.memberMethods MojoGrimoire.Parse.besideMember MojoGrimoire.Parse.memberOperation
*Rule: a member beside an operator.* `q + .c` is the call `q.__add__(.c)`, so the
type expected of `.c` is that of the method's parameter:

```
struct Q:
    comptime A = 7
    def __add__(self, n: Int) -> Int: ...

print(q + .MAX)  # q.__add__(Int.MAX)
print(q + .A)    # unknownAttribute: Int has no A
```

A struct with no such method is a `missingMethod`, and one with several is an
`ambiguousCall`, before `.c` is looked at. A member on the left asks the reflected
method: `.c + q` is `q.__radd__(.c)`, and `.c < q` is `q.__gt__(.c)`. When there is no
such method, or more than one, the member has no type.

Beside a value of any other type, `.c` has the type of that value, but after `s *`
for a text `s` it is an `Int`. `and` and `or` expect no type of either side.
:::

:::readable MojoGrimoire.Parse.sameTypeMembers
*Rule: `min` and `max`.* All arguments have one type, so a member has the
type of the others: `max(1, .MAX)` is `Int.MAX`.
:::

```pins
```
