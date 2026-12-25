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

:::readable MojoGrimoire.Parse.FilePiece.isBroken MojoGrimoire.Parse.pieceError MojoGrimoire.Parse.errorWith MojoGrimoire.Parse.cutBehind MojoGrimoire.Parse.cutBody
*Rule: the statement with the error.* The error of a body is at the last
statement without which the body has none, or in the heads or the block that
come before this statement.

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

MojoGrimoire.Parse.Piece.isMarked 17243546946734967408

MojoGrimoire.Parse.markedFunction 4813807150708717122

MojoGrimoire.Parse.markedItem 9203260054833199012

MojoGrimoire.Parse.markedMember 12488509661392332867

MojoGrimoire.Parse.pieceError 2421950398501827113

MojoGrimoire.Parse.errorWith 3629362151672841558

MojoGrimoire.Parse.cutBody 17200377883225067309

MojoGrimoire.Parse.FirstSyntax 13432832685689402728

MojoGrimoire.Parse.FirstSyntax.add 1499911713814979825

MojoGrimoire.Parse.cutAfterMember 7334330839734135416

MojoGrimoire.Parse.cutErrors 10517152422457784330

MojoGrimoire.Parse.namesIn 1555200115470528206

MojoGrimoire.Parse.onlyDots 16086618529149978956

MojoGrimoire.Parse.emptyLater 8874452108055448445

MojoGrimoire.Parse.cutFile 16404917355330784547

MojoGrimoire.Parse.cutTry 2488973782810797701
```
