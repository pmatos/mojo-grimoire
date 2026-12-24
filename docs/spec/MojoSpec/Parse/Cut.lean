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

#doc (Manual) "The place of a syntax error: readable blocks" =>

:::moduleDocs
:::

Which error of a file with syntax errors comes first depends on the order in
which its declarations are looked at. For this, each syntax error is a name that
nothing declares, at the place of the error.

:::readable MojoGrimoire.Parse.HeldBlock MojoGrimoire.Parse.Start MojoGrimoire.Parse.bodyStarts MojoGrimoire.Parse.syntaxPrefix MojoGrimoire.Parse.syntaxName MojoGrimoire.Parse.markedLine MojoGrimoire.Parse.endBlocks MojoGrimoire.Parse.cutAt
*Definition: a body with an error at a statement.* The statements of a body start
at its first token, after the end of a line, after a `;` and after the `:` of a
header with a block. A line that is deeper than the one before it, where no
header calls for a block, is a statement of its own. The error of a statement
stands in its place and ends the body: each block that is open there ends with
it, and an open `try` gets an empty `except`.
:::

:::readable MojoGrimoire.Parse.chainHeads MojoGrimoire.Parse.headsAt MojoGrimoire.Parse.caseHeads MojoGrimoire.Parse.matchHeadsAt MojoGrimoire.Parse.FilePiece.isBroken MojoGrimoire.Parse.pieceError MojoGrimoire.Parse.errorWith MojoGrimoire.Parse.cutBehind MojoGrimoire.Parse.cutMatch MojoGrimoire.Parse.cutInside MojoGrimoire.Parse.cutManagers MojoGrimoire.Parse.cutBody
*Rule: the statement with the error.* The error of a body is at the last
statement without which the body has none. The conditions of a chain of `if`,
`elif` and `else` are read before all of its blocks. So an error in a later
condition, or a missing `:` after `else`, comes before the errors in the
blocks above it, and it stands in the place of the whole chain.

What a `match` takes is evaluated first. Then the heads of all its cases are read,
before the pattern or the block of any of them is looked at. So an error in a
later head comes before the errors in the blocks above it, but after one in what
the `match` takes. The managers of a `with` are read one by one. An `except` that
is an error comes after the block of its `try`.

When a statement is complete and something follows it on its line, the statement
stays and the error stands after it. So in `nosuch y` the unknown `nosuch` comes
first. A `var` with only a name is not complete.
:::

:::readable MojoGrimoire.Parse.Piece.isMarked MojoGrimoire.Parse.markedFunction MojoGrimoire.Parse.markedItem MojoGrimoire.Parse.FilePiece.errorInField MojoGrimoire.Parse.markedMember
*Definition: an error outside a body.* An error in the signature of a function is
one in the type of its parameters, and an error in a constant is its value. An
error in the header of a type counts as a trait that the type names, so it is
found where the type is first used. An error among the fields counts as the type
of a field, which comes after the signatures of the initializers. Where a member
is none, or has no name, not even these are read.
:::

:::readable MojoGrimoire.Parse.FirstSyntax MojoGrimoire.Parse.FirstSyntax.add MojoGrimoire.Parse.cutAfterMember MojoGrimoire.Parse.cutErrors
*Rule: every piece has its own error.* After a syntax error the rest of its
piece is not read, but the other pieces are. What follows a field or a constant
that is complete, but not a case, on its line or on a deeper line under it, is an error of the
second round, at the place of this member. A line that stands left of the
members' column is an error among the fields.
:::

:::readable MojoGrimoire.Parse.namesIn MojoGrimoire.Parse.onlyDots MojoGrimoire.Parse.emptyLater MojoGrimoire.Parse.cutFile
*Definition: the file up to the first error.* The bodies after the first
syntax error in the order of the pieces are empty, and the declarations after it
that nothing before it uses are left out. A method whose body is `...` keeps it,
as a trait requires it. In a program of several files the declarations of the
main file, members included, come before those of the others.
:::

```pins
MojoGrimoire.Parse.FilePiece.isBroken 3637411750568404677

MojoGrimoire.Parse.cutBehind 13113148885741883387

MojoGrimoire.Parse.FilePiece.errorInField 4498259644588686859

MojoGrimoire.Parse.syntaxPrefix 1289125699537322682

MojoGrimoire.Parse.syntaxName 2441883186114165768

MojoGrimoire.Parse.markedLine 6461386226292052601

MojoGrimoire.Parse.Piece.isMarked 17243546946734967408

MojoGrimoire.Parse.markedFunction 4813807150708717122

MojoGrimoire.Parse.markedItem 9203260054833199012

MojoGrimoire.Parse.markedMember 12488509661392332867

MojoGrimoire.Parse.HeldBlock 13547228452080903431

MojoGrimoire.Parse.Start 8302208747228197501

MojoGrimoire.Parse.bodyStarts 2704848825864269947

MojoGrimoire.Parse.endBlocks 3421058543875591573

MojoGrimoire.Parse.cutAt 17106805266124608895

MojoGrimoire.Parse.chainHeads 1530769069943676444

MojoGrimoire.Parse.headsAt 15551415779733821349

MojoGrimoire.Parse.pieceError 2421950398501827113

MojoGrimoire.Parse.errorWith 3629362151672841558

MojoGrimoire.Parse.cutBody 3897032149423597992

MojoGrimoire.Parse.FirstSyntax 13432832685689402728

MojoGrimoire.Parse.FirstSyntax.add 1499911713814979825

MojoGrimoire.Parse.cutAfterMember 7334330839734135416

MojoGrimoire.Parse.cutErrors 10517152422457784330

MojoGrimoire.Parse.namesIn 1555200115470528206

MojoGrimoire.Parse.onlyDots 16086618529149978956

MojoGrimoire.Parse.emptyLater 8874452108055448445

MojoGrimoire.Parse.cutFile 16404917355330784547

MojoGrimoire.Parse.caseHeads 7798820567802820302

MojoGrimoire.Parse.matchHeadsAt 4593473506538709268

MojoGrimoire.Parse.cutMatch 7943909370269332641

MojoGrimoire.Parse.cutInside 9310582483237751551

MojoGrimoire.Parse.cutManagers 4768353941752320895
```
