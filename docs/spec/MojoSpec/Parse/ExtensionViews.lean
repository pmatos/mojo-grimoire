import VersoManual
import MojoGrimoire.Parse.ExtensionViews
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Which extensions a use sees" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.seenExtensions MojoGrimoire.Parse.starModule?
*Rule: what a file sees.* A use of a member sees the extensions of its own file, wherever
they stand in it, and those of the files that it imports with `*`. Of a file that it imports
names from, it sees what that file saw when the name was looked up. That is at the import
in the main file, and at the first use of the name in any other. An `import b` shows no
extension. An import in a function shows its extensions to that function alone, and they come first.
:::

:::readable MojoGrimoire.Parse.lookAtHeads MojoGrimoire.Parse.lookAtStruct MojoGrimoire.Parse.seenMember
*Rule: looking at the name of the struct.* The first use that sees an extension looks up the name of
the struct in the file of the extension, which can show that file, and those that import it
with `*`, more extensions from the next use on.
:::

:::readable MojoGrimoire.Parse.resolveSignature MojoGrimoire.Parse.useStarred
*Rule: what a use of a declaration looks up.* The first use of a declaration through `import *` looks up the names in its
signature, in the file that declares it. These can show that file more extensions.
:::

:::readable MojoGrimoire.Parse.memberViewName MojoGrimoire.Parse.useView
*Convention.* A use of a member that an extension may give has a name here that tells which
extensions it sees. Where it sees all that the struct has, it is the name of the member.
:::

```pins

MojoGrimoire.Parse.seenExtensions 791193811505393930

MojoGrimoire.Parse.starModule? 7930497322964140881

MojoGrimoire.Parse.lookAtHeads 15080540203854468578

MojoGrimoire.Parse.lookAtStruct 14152603063106613710

MojoGrimoire.Parse.seenMember 12941619489699523866

MojoGrimoire.Parse.resolveSignature 4812481719970804523

MojoGrimoire.Parse.useStarred 13994184119258806894

MojoGrimoire.Parse.memberViewName 14937532762513853952

MojoGrimoire.Parse.useView 10968745612692977246

```
