import VersoManual
import MojoGrimoire.Parse.ExtensionMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The members that a use finds" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.ExtensionMember MojoGrimoire.Parse.FoundExtension.membersOf MojoGrimoire.Parse.StructMember MojoGrimoire.Parse.ownMembers MojoGrimoire.Parse.ExtendedStructs
*Definition: the members of a struct with extensions.* A struct has its own members, and those
that each of its extensions adds.
:::

:::readable MojoGrimoire.Parse.MemberView.finds MojoGrimoire.Parse.MemberView.isWhole MojoGrimoire.Parse.partialViews
*Rule: what a name finds.* A use of a member finds the one of the struct first, then those of
the extensions that it sees, in the order in which it sees them. When the first one found is a method, the
methods of that name are one set of overloads. When it is a constant, it is found alone, and
the others are hidden.
:::

:::readable MojoGrimoire.Parse.StructMember.under MojoGrimoire.Parse.extensionTokens MojoGrimoire.Parse.viewNumber? MojoGrimoire.Parse.viewsIn MojoGrimoire.Parse.withoutViews
*Convention.* Where uses see different extensions, the struct has the members that each kind of use finds
once more, under the name of that kind of use. A member that another one hides everywhere keeps a name that
nothing uses, since it is still checked.
:::

```pins

MojoGrimoire.Parse.ExtensionMember 3753663511419050403

MojoGrimoire.Parse.FoundExtension.membersOf 13465490457691358916

MojoGrimoire.Parse.StructMember 7954861539420988388

MojoGrimoire.Parse.ownMembers 194875732813720209

MojoGrimoire.Parse.ExtendedStructs 450104059004096486

MojoGrimoire.Parse.MemberView.finds 12007626753766705293

MojoGrimoire.Parse.MemberView.isWhole 5835780618367217869

MojoGrimoire.Parse.partialViews 14583967984803731335

MojoGrimoire.Parse.StructMember.under 6358981271499037247

MojoGrimoire.Parse.extensionTokens 16295186022703051280

MojoGrimoire.Parse.viewNumber? 12253256511880840479

MojoGrimoire.Parse.viewsIn 2519449317522156045

MojoGrimoire.Parse.withoutViews 14498983059793505397

```
