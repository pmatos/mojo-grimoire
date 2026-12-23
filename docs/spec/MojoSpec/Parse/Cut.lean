import VersoManual
import MojoGrimoire.Parse.Cut
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.Cut` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "What stands before a syntax error: readable blocks" =>

:::moduleDocs
:::

The first syntax error of a file is the first in the order of the pieces, not of
the lines. What stands before it, in that order, is a file of its own.

:::readable MojoGrimoire.Parse.HeldBlock MojoGrimoire.Parse.Start MojoGrimoire.Parse.bodyStarts MojoGrimoire.Parse.endBlocks MojoGrimoire.Parse.cutAt
*Definition: a body cut before a statement.* The statements of a body start
at its first token, after the end of a line, after a `;` and after the `:` of a
header with a block. A body that is cut before one of them keeps all before it,
and each block that is open there ends with `pass`. An open `try` gets an empty
`except`.
:::

:::readable MojoGrimoire.Parse.chainHeads MojoGrimoire.Parse.headsAt MojoGrimoire.Parse.pieceError MojoGrimoire.Parse.errorWith MojoGrimoire.Parse.cutBody
*Rule: the statement with the error.* A body with a syntax error is cut before
the last statement without which it has none. The conditions of a chain of `if`,
`elif` and `else` are read before all of its blocks. So an error in a later
condition, or a missing `:` after `else`, comes before the errors in the
blocks above it, and the body is cut before the whole chain.
:::

:::readable MojoGrimoire.Parse.Broken MojoGrimoire.Parse.FirstSyntax MojoGrimoire.Parse.FirstSyntax.add MojoGrimoire.Parse.cutAfterMember MojoGrimoire.Parse.cutErrors
*Rule: the first syntax error.* Of the errors in several pieces, that of the
first piece in their order comes first, and each piece is cut at its own. A
piece whose signature has an error is left out whole, and so is a type with an
error in its fields. What follows a field or a constant that is complete is an
error of the second round, at the place of this member.
:::

:::readable MojoGrimoire.Parse.namesIn MojoGrimoire.Parse.cutUses
*Rule: declarations that are used before their place.* The signature of a
function, and the fields of a type, are read where the first piece uses them, if
this is before their own place. An error in them comes at this use, and the body
with the use is cut before the statement that has it. The body of what is used
waits for its place.
:::

:::readable MojoGrimoire.Parse.onlyDots MojoGrimoire.Parse.emptyLater MojoGrimoire.Parse.cutFile
*Definition: the file before the first error.* The bodies after the first
error are empty, and the declarations after it that nothing before it uses are
left out. A method whose body is `...` keeps it, as a trait requires it.
:::

```pins
MojoGrimoire.Parse.HeldBlock 13547228452080903431

MojoGrimoire.Parse.Start 8302208747228197501

MojoGrimoire.Parse.bodyStarts 10776637902200038393

MojoGrimoire.Parse.endBlocks 14322227960639286251

MojoGrimoire.Parse.cutAt 9298164079052987641

MojoGrimoire.Parse.chainHeads 1530769069943676444

MojoGrimoire.Parse.headsAt 3976406822696587507

MojoGrimoire.Parse.pieceError 12179969888958451479

MojoGrimoire.Parse.errorWith 3629362151672841558

MojoGrimoire.Parse.cutBody 14691454650653580430

MojoGrimoire.Parse.Broken 118052484242777320

MojoGrimoire.Parse.FirstSyntax 1684925849280066271

MojoGrimoire.Parse.FirstSyntax.add 2379175771256641824

MojoGrimoire.Parse.cutAfterMember 12428843975608025777

MojoGrimoire.Parse.cutErrors 6225645101476245932

MojoGrimoire.Parse.namesIn 1555200115470528206

MojoGrimoire.Parse.cutUses 16753020378438385903

MojoGrimoire.Parse.onlyDots 16086618529149978956

MojoGrimoire.Parse.emptyLater 414694465671406908

MojoGrimoire.Parse.cutFile 16598807002351830879
```
