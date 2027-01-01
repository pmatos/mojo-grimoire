import VersoManual
import MojoGrimoire.Comptime.SeenMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The member that a use means" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.memberOfView? MojoGrimoire.Comptime.seenName MojoGrimoire.Comptime.seenPlace MojoGrimoire.Comptime.noteWitness MojoGrimoire.Comptime.seenMembers
*Rule: extensions matter for their struct alone.* Which extensions a use sees makes a difference only for a value
of a struct that has the member from an extension. For any other type, and for a type parameter, whose members are those
of its traits, the use means the member of its name. Where two extensions give the struct such a method, a
call on a value of a type parameter runs the one of the extension that lists the trait.
:::

```pins

MojoGrimoire.Comptime.memberOfView? 8690274310409091304

MojoGrimoire.Comptime.seenName 13498222584849737580

MojoGrimoire.Comptime.seenPlace 2057428725472916630

MojoGrimoire.Comptime.noteWitness 17694701758054851515

MojoGrimoire.Comptime.seenMembers 9199883051137007709

```
