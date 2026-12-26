import VersoManual
import MojoGrimoire.Parse.MemberOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members beside operators and in calls" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.memberMethods MojoGrimoire.Parse.declaredMethods MojoGrimoire.Parse.besideMember MojoGrimoire.Parse.memberOperation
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
for a text `s` it is an `Int`, and in `.c + s` it has no type. Nor has `.c` before an array, or added to a list.
Braces with names on the left have the type of a parameter only. `and` and `or` expect no type of either side.
:::

:::readable MojoGrimoire.Parse.leftOperandTy
*Rule: what an operator expects of its left operand.* Members have the types given above. A left operand in braces takes the type of a
vector on the right, and in a comparison also that of a dictionary or a set.
:::

:::readable MojoGrimoire.Parse.sameTypeMembers
*Rule: `min` and `max`.* All arguments have one type, so a member has the
type of the others: `max(1, .MAX)` is `Int.MAX`. So has one that starts with a member, `.a.b(x)`,
here and beside an operator.
:::

```pins
MojoGrimoire.Parse.memberMethods 6801627289303133986

MojoGrimoire.Parse.besideMember 1301399271890746233

MojoGrimoire.Parse.memberOperation 7000635623957901225

MojoGrimoire.Parse.sameTypeMembers 6833012504608025786
MojoGrimoire.Parse.leftOperandTy 11442997185196316687
MojoGrimoire.Parse.declaredMethods 10199276388512508954
```
