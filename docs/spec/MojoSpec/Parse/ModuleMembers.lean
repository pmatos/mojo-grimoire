import VersoManual
import MojoGrimoire.Parse.ModuleMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The members that a program needs" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.HeldMember MojoGrimoire.Parse.Held MojoGrimoire.Parse.memberNameOf MojoGrimoire.Parse.holdItem MojoGrimoire.Parse.Held.all
*Definition: a struct of another file.* The program holds the fields of a
struct that it needs, and of its methods and constants only those that it
needs too.
:::

:::readable MojoGrimoire.Parse.comparisonSymbols MojoGrimoire.Parse.usedMembers MojoGrimoire.Parse.needsMember MojoGrimoire.Parse.libraryRequired MojoGrimoire.Parse.requiredMethods
*Rule: the members that are needed.* A method or a constant is needed when a
declaration that the program needs has its name after a `.`, on a value of any
type. The comparison methods are needed when their operators are used. The
initializers, the destructor and the other methods of the language's own are
always needed. For a struct that conforms to a trait, so are the methods that
a trait requires. An error in a method that is not needed is not reported.
:::

```pins

MojoGrimoire.Parse.HeldMember 15250856950233636907

MojoGrimoire.Parse.Held 17233767537636425861

MojoGrimoire.Parse.memberNameOf 11295464795211822052

MojoGrimoire.Parse.holdItem 1749227548049498524

MojoGrimoire.Parse.Held.all 8913511228262702117

MojoGrimoire.Parse.comparisonSymbols 6556175634734236758

MojoGrimoire.Parse.usedMembers 3507885242192670577

MojoGrimoire.Parse.needsMember 6511006735202575239

MojoGrimoire.Parse.libraryRequired 10199065617353444784

MojoGrimoire.Parse.requiredMethods 13877385830299954
```
