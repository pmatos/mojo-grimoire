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
and `**`: `1 + ko` and `n ** ko` are `ambiguousCall`.
:::

:::readable MojoGrimoire.Parse.unsettledIndex? MojoGrimoire.Parse.functionSubscript? MojoGrimoire.Parse.unsettledSubscript?
*Rule: the name of several functions in a subscript.* As an index it is
`typeMismatch` for a struct and a number, whose getter takes one type, and
`ambiguousCall` for a list, a range and a text, whose getters take several. The
name itself with a subscript, `ko[0]`, is still the name of several functions. An
unknown name in the index is the first error.
:::

:::readable MojoGrimoire.Parse.discardedArm
*Rule: the name of several functions as an arm.* When the arms of a conditional
have no type in common, each arm's own errors come first. The name of several
functions has none of its own beside an arm that has a type, so
`ko if b else 1` is the error of the two arms.
:::

```pins

MojoGrimoire.Parse.unsettledName? 13781147039355083413

MojoGrimoire.Parse.takesFunction 9351638097159944406

MojoGrimoire.Parse.unsettledRight? 3115167640811977612

MojoGrimoire.Parse.unsettledIndex? 7574250285675371295

MojoGrimoire.Parse.functionSubscript? 17859305768058123533

MojoGrimoire.Parse.unsettledSubscript? 2735692338768558618

MojoGrimoire.Parse.discardedArm 2349743886642595706
```
