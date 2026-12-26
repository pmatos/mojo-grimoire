import VersoManual
import MojoGrimoire.Parse.MemberOperands
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members and braces beside operators, and members in calls" =>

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

:::readable MojoGrimoire.Parse.holdsValues
*Definition: braces that hold values.* `{1}` and `{1, 2}` hold values, while `{}` holds nothing and `{1: 2}` holds
a key with its value.
:::

:::readable MojoGrimoire.Parse.operandBeside
*Rule: braces beside an operator.* A literal in braces is the argument of the operator's method as well, and takes the
type of its parameter:

```
print(c + {1})    # c.__add__({1})
print({1} + c)    # c.__radd__({1})
print({1} == c)   # C({1}) == c, where C compares
print(x - {2})    # x - Int(2)
print({1, 2} | s) # the union of two sets
```

Numbers, truth values and vectors have the reflected methods, and a text has the one of `+`, which takes
braces that hold a value. The other types of the library have none, so there a left operand in
braces is a set or a dictionary by itself. Braces that make no value of the type of
the parameter have a type of their own too, which the operator does not take.
:::

:::readable MojoGrimoire.Parse.sameTypeMembers
*Rule: `min` and `max`.* All arguments have one type, so a member has the
type of the others: `max(1, .MAX)` is `Int.MAX`. So has one that starts with a member, `.a.b(x)`,
here and beside an operator.
:::

```pins
MojoGrimoire.Parse.memberMethods 6801627289303133986

MojoGrimoire.Parse.besideMember 11113833124661608543

MojoGrimoire.Parse.memberOperation 7000635623957901225

MojoGrimoire.Parse.holdsValues 13109279986513891288

MojoGrimoire.Parse.sameTypeMembers 6833012504608025786
MojoGrimoire.Parse.operandBeside 6023494700886360443
MojoGrimoire.Parse.declaredMethods 10199276388512508954
```
