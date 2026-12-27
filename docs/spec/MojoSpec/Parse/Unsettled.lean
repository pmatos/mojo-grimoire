import VersoManual
import MojoGrimoire.Parse.Unsettled
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names of several functions as operands: readable blocks" =>

:::moduleDocs
:::

In these rules `ko` is the name of two functions of the program, and `n` a
variable of the type `Int`.

:::readable MojoGrimoire.Parse.unsettledName? MojoGrimoire.Parse.takesFunction MojoGrimoire.Parse.unsettledRight?
*Rule: the name of several functions as an operand.* The method of the operator
says which error it is. `n - ko` and `n < ko` are `typeMismatch`, since the
method takes a number. So is `s + ko` for a struct with one `__add__`; with
several of them it is `noMatchingMethod`, as none takes the name. A number
literal or a text on the left does not tell a type, and neither do `and`, `or`
and `**`: `1 + ko` and `n ** ko` are `ambiguousCall`. An array has no such
method, whatever the operand: `missingMethod`. A method of a value named without a
call is no such name, though it is marked as one.
:::

:::readable MojoGrimoire.Parse.updateValue
*Rule: the name of several functions in an augmented assignment.* `n += ko` and
`b &= ko` are `typeMismatch`, and `t += ko` for a text `ambiguousCall`. Where the type
of the place lacks the method of the operator, that is the error, `missingMethod`, as
for `b += ko` and an array. A method named without a call, `n += v.m`, is a
`typeMismatch` for a text too, and `noMatchingMethod` for a struct with several
methods of the operator.
:::

:::readable MojoGrimoire.Parse.unsettledIndex? MojoGrimoire.Parse.functionSubscript? MojoGrimoire.Parse.unsettledSubscript?
*Rule: the name of several functions in a subscript.* As an index it is
`typeMismatch` for a struct and a number, whose getter takes one type, and
`ambiguousCall` for a list, a range and a text, whose getters take several. The
name itself with a subscript, `ko[0]`, is still the name of several functions. An
unknown name in the index is the first error. A generic function takes type
arguments there instead (`genericValue?`).
:::

:::readable MojoGrimoire.Parse.discardedArm
*Rule: the name of several functions as an arm.* When the arms of a conditional
have no type in common, each arm's own errors come first. The name of several
functions has none of its own beside an arm that has a type, so
`ko if b else 1` is the error of the two arms. A method named without a call has an
error of its own there, and the list literal `[]` has none.
:::

:::readable MojoGrimoire.Parse.settledRight
*Rule: several functions as the operand of a struct.* When the left operand is a struct whose
one method for the operator takes a function, the right operand is the function whose type
fits, as it is for an argument of a call.
:::

```pins

MojoGrimoire.Parse.unsettledName? 15654502398802905454

MojoGrimoire.Parse.takesFunction 9351638097159944406

MojoGrimoire.Parse.unsettledRight? 15834156959147276888

MojoGrimoire.Parse.unsettledIndex? 7574250285675371295

MojoGrimoire.Parse.functionSubscript? 10408575250054376561

MojoGrimoire.Parse.unsettledSubscript? 4183807725396580140

MojoGrimoire.Parse.discardedArm 580101868510199388

MojoGrimoire.Parse.updateValue 14649464891417522763

MojoGrimoire.Parse.settledRight 11142147028983901385
```
