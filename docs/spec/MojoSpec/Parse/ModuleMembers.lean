import VersoManual
import MojoGrimoire.Parse.ModuleMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The members that a program needs" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.HeldMember MojoGrimoire.Parse.Held MojoGrimoire.Parse.memberNameOf MojoGrimoire.Parse.takesDocstring MojoGrimoire.Parse.joinDocstrings MojoGrimoire.Parse.holdItem MojoGrimoire.Parse.Held.all
*Definition: a struct of another file.* The program holds the fields of a
struct that it needs, and of its methods and constants only those that it
needs too. The docstring of a field or a constant, a string literal alone on
the line after it, goes with it. Any other string literal alone on its line
is an error, whichever members are needed.
:::

:::readable MojoGrimoire.Parse.comparisonSymbols MojoGrimoire.Parse.usedMembers MojoGrimoire.Parse.needsMember MojoGrimoire.Parse.libraryRequired MojoGrimoire.Parse.requiredMembers
*Rule: the members that are needed.* A method or a constant is needed when a
declaration that the program needs has its name after a `.`, on a value of any
type. The comparison methods are needed when their operators are used. The
initializers, the destructor and the other methods of the language's own are
always needed. For a struct that conforms to a trait, so are the methods and
constants that a trait requires, and `Value` and `value` where a program names strategies. An error in a method that is not needed is not reported.
:::

```pins
MojoGrimoire.Parse.takesDocstring 2920954174668895289

MojoGrimoire.Parse.joinDocstrings 3003846430678119496


MojoGrimoire.Parse.HeldMember 15250856950233636907

MojoGrimoire.Parse.Held 17233767537636425861

MojoGrimoire.Parse.memberNameOf 3003313648629949186

MojoGrimoire.Parse.holdItem 11473136796552548085

MojoGrimoire.Parse.Held.all 15412769544778368694

MojoGrimoire.Parse.comparisonSymbols 13581111160034863956

MojoGrimoire.Parse.usedMembers 16614711495510451188

MojoGrimoire.Parse.needsMember 821016711382615098

MojoGrimoire.Parse.libraryRequired 9101983045201090978

MojoGrimoire.Parse.requiredMembers 242833622375409655
```
