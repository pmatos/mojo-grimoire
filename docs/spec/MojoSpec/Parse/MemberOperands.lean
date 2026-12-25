import VersoManual
import MojoGrimoire.Parse.MemberOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members beside operators and in calls" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isUntypedFault
*Definition: members with no type.* `.c` and `.c(…)`, with no type before the point,
are an error where none is expected of them either: `caseWithoutType`.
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

Values in braces beside a vector are of its type too: `v + {1, 2}` adds a vector
that `{1, 2}` makes.
:::

:::readable MojoGrimoire.Parse.leftOperandTy MojoGrimoire.Parse.rightOperand
*Rule: what an operator expects of its operands.* Members have the types given above. A right
operand in braces beside a dictionary or a set takes its type; one that does not fit keeps a
type of its own, which the operator does not take. A left operand in braces takes the type of the
right one in a comparison only.
:::

:::readable MojoGrimoire.Parse.sameTypeMembers
*Rule: `min` and `max`.* All arguments have one type, so a member has the
type of the others: `max(1, .MAX)` is `Int.MAX`.
:::

```pins
MojoGrimoire.Parse.isUntypedFault 12310616609156998809

MojoGrimoire.Parse.memberMethods 1715834082243495893

MojoGrimoire.Parse.besideMember 1651393857922961047

MojoGrimoire.Parse.memberOperation 10719237593564615544

MojoGrimoire.Parse.sameTypeMembers 14941934374093408330

MojoGrimoire.Parse.leftOperandTy 12406119729051121777

MojoGrimoire.Parse.rightOperand 11664872843814803329
```
