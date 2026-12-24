import VersoManual
import MojoGrimoire.Parse.Pieces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.Pieces` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The declarations of a file: readable blocks" =>

:::moduleDocs
:::

A file with a syntax error is still read as far as this error. For that it is
taken apart into its declarations.

:::readable MojoGrimoire.Parse.takeBlock MojoGrimoire.Parse.takeLine MojoGrimoire.Parse.takeHead
*Definition: a line and its block.* A line at some depth goes with the block
under it, which ends where the depth of the line is reached again. The header of
a declaration ends at the first `:` outside brackets.
:::

:::readable MojoGrimoire.Parse.typeWords MojoGrimoire.Parse.Piece MojoGrimoire.Parse.Piece.tokens MojoGrimoire.Parse.pieceOf MojoGrimoire.Parse.splitPieces
*Definition: pieces.* A piece is a function, a type, a constant or another
line, with its decorators. It has the word that starts it, its name, its header
and its body. A `def` with `async` before it, and `fn`, start a piece as `def`
does.
:::

:::readable MojoGrimoire.Parse.FilePiece MojoGrimoire.Parse.emptyBlock MojoGrimoire.Parse.FilePiece.tokens MojoGrimoire.Parse.withMembers MojoGrimoire.Parse.filePieces MojoGrimoire.Parse.fileTokens
*Definition: the file as pieces.* A file is the list of its pieces at file
scope, and a `struct`, an `enum`, a `union` or a `trait` holds those of its members. Pieces that are
left out are absent from the file that the others make. A type with none of its
members left has the body `pass`.
:::

:::readable MojoGrimoire.Parse.PieceKey MojoGrimoire.Parse.PieceKey.before MojoGrimoire.Parse.pieceAt MojoGrimoire.Parse.changePiece MojoGrimoire.Parse.Piece.isLate MojoGrimoire.Parse.pieceOrder
*Rule: the order of the pieces.* The functions, the types and the constants at
file scope come first, from top to bottom, and a type with its fields. After all
of them come the methods and the constants of the types, from top to bottom. In a
program of several files the main file goes through all of this first.
:::

:::readable MojoGrimoire.Parse.Piece.startsBy MojoGrimoire.Parse.FilePiece.column MojoGrimoire.Parse.leftOf MojoGrimoire.Parse.FilePiece.memberError MojoGrimoire.Parse.pieceOfLine
*Definition: the piece of a line.* A line belongs to the last piece that starts
on it or before it. A field or a case belongs to its type, and so does a member that is an
error as a member, by its name or its first word. A line that stands left of the
members' column, but not at the column of the type, belongs to the type too. Of several
declarations on one line, the first with an error has the line.
:::

```pins
MojoGrimoire.Parse.FilePiece.column 7057308685726076089

MojoGrimoire.Parse.leftOf 15670561748798178279

MojoGrimoire.Parse.takeBlock 6779692578089881605

MojoGrimoire.Parse.takeLine 3183927603798967504

MojoGrimoire.Parse.takeHead 1493427941346750363

MojoGrimoire.Parse.Piece 7997693934128587454

MojoGrimoire.Parse.Piece.tokens 992137844373709827

MojoGrimoire.Parse.pieceOf 937388736209034526

MojoGrimoire.Parse.splitPieces 3137112871707589795

MojoGrimoire.Parse.FilePiece 14521089008242681431

MojoGrimoire.Parse.emptyBlock 1297295927232415600

MojoGrimoire.Parse.FilePiece.tokens 1236175826328558671

MojoGrimoire.Parse.withMembers 10232021948862831315

MojoGrimoire.Parse.filePieces 13687986033840282585

MojoGrimoire.Parse.fileTokens 7728067423888281620

MojoGrimoire.Parse.PieceKey 884741672274766764

MojoGrimoire.Parse.PieceKey.before 13833074997608404734

MojoGrimoire.Parse.pieceAt 5784392949277919986

MojoGrimoire.Parse.changePiece 2887151835538772700

MojoGrimoire.Parse.Piece.isLate 15233505913562043183

MojoGrimoire.Parse.pieceOrder 4829471128468084772

MojoGrimoire.Parse.Piece.startsBy 2440807589778278998

MojoGrimoire.Parse.pieceOfLine 160755705048282518

MojoGrimoire.Parse.typeWords 4143712097997790767

MojoGrimoire.Parse.FilePiece.memberError 8310344596773528186
```
