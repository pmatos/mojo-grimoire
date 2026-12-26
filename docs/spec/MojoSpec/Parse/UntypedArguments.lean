import VersoManual
import MojoGrimoire.Parse.UntypedArguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments with no type of their own" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.startName? MojoGrimoire.Parse.placeStartName?
*Definition: an expression that starts with a member.* `.c`, `.c.x`, `.c(…)` and `.c[i].m()` start with
the member `c`. The type that is expected where the whole stands is the one in which `c` is looked up.
:::

:::readable MojoGrimoire.Parse.absentMember MojoGrimoire.Parse.memberArgument? MojoGrimoire.Parse.bracesArgument?
*Rule: such an argument of a function of the library.* A function with several declarations
does not tell which one is meant, `noMatchingInit`. One declared once for a value of any type
leaves the type of a member open, `arityMismatch`, and braces with names fit no value of any type,
`typeMismatch`:

```
print(len(.a))      # noMatchingInit
print(abs(.MIN))    # arityMismatch
print(abs({n=1}))   # typeMismatch
print(String(.a))   # unknownAttribute: looked up in a view of a text
print(Int(.MAX))    # ambiguousCall
```
:::

:::readable MojoGrimoire.Parse.raisedOperand
*Rule: `raise` expects an `Error`.* So `raise .a` is `unknownAttribute`, and `raise {n=1}` is
`noMatchingInit`.
:::

```pins

MojoGrimoire.Parse.startName? 9070383711247234616

MojoGrimoire.Parse.placeStartName? 12558660558231820352

MojoGrimoire.Parse.absentMember 14282874265393437932

MojoGrimoire.Parse.memberArgument? 558376655085402008

MojoGrimoire.Parse.bracesArgument? 16665402301702673981

MojoGrimoire.Parse.raisedOperand 14992546165672400973
```
