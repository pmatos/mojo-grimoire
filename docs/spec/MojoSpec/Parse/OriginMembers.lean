import VersoManual
import MojoGrimoire.Parse.OriginMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members that are the same for every origin" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.splitBracket MojoGrimoire.Parse.bracketParams MojoGrimoire.Parse.originMember? MojoGrimoire.Parse.comptimeMembers MojoGrimoire.Parse.dropArguments MojoGrimoire.Parse.withoutOrigins
*Rule: a member with an origin for a parameter.* After
`comptime N[m: Bool, //, o: Origin[mut=m]] = T`, where $`T` mentions neither $`m` nor
$`o`, each `Self.N[…]` is $`T`.
:::

```pins
MojoGrimoire.Parse.splitBracket 16257911537512284717

MojoGrimoire.Parse.bracketParams 5707135316640551828

MojoGrimoire.Parse.originMember? 4811050441656154614

MojoGrimoire.Parse.comptimeMembers 15415421575603064582

MojoGrimoire.Parse.dropArguments 93970009428668893

MojoGrimoire.Parse.withoutOrigins 15254503841838889785
```
