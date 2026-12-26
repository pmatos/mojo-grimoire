import VersoManual
import MojoGrimoire.Parse.OriginMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members that are the same for every origin" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.splitBracket MojoGrimoire.Parse.bracketParams MojoGrimoire.Parse.originMember? MojoGrimoire.Parse.comptimeMembers MojoGrimoire.Parse.dropArguments MojoGrimoire.Parse.boundsIterable MojoGrimoire.Parse.withoutOrigins
*Rule: a member with an origin for a parameter.* After
`comptime N[m: Bool, //, o: Origin[mut=m]] = T`, where $`T` mentions neither $`m` nor
$`o`, each `Self.N[…]` is $`T`. The member `IteratorType` of a type
parameter bounded by `Iterable` is read in the same way.
:::

:::readable MojoGrimoire.Parse.openMember? MojoGrimoire.Parse.openMembers MojoGrimoire.Parse.asksMember MojoGrimoire.Parse.leaveOpen
*Rule: a member that passes its origin on.* `comptime N[m: Bool, //, o: Origin[mut=m]] = W[o]` says
no more than that $`N` is a $`W` when nothing in the program asks for it with `.N`. Then it is read as `comptime N = W`,
which leaves the origin open. So it is with `W[Self.T, o]`. This is how a struct with an iterator that refers to it declares `Iterable`.
:::

```pins
MojoGrimoire.Parse.splitBracket 16257911537512284717

MojoGrimoire.Parse.bracketParams 5707135316640551828

MojoGrimoire.Parse.originMember? 4811050441656154614

MojoGrimoire.Parse.comptimeMembers 15415421575603064582

MojoGrimoire.Parse.dropArguments 93970009428668893

MojoGrimoire.Parse.withoutOrigins 10470923269511773478

MojoGrimoire.Parse.openMember? 6234513859834257767

MojoGrimoire.Parse.openMembers 15727636236133888361

MojoGrimoire.Parse.asksMember 14210483930897254417

MojoGrimoire.Parse.leaveOpen 4836865559969547411

MojoGrimoire.Parse.boundsIterable 14566462572633209243
```
