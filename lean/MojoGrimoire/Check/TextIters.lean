import MojoGrimoire.Check.TextPieces

/-!
What an iterator over a text asks the text (#1820).

An iterator, `s.codepoints()`, is a struct of the library that holds the part of
the text that is still to come (`MojoGrimoire.Parse.textIterSource`). It asks that
part for its first part and for the number of its parts.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The first part of a text, or the number of its parts when `counts`: those that
the method `piece` gives a loop (`loopedPieces`). The text may never die
(`lasting`). No program can write the name of the operation. -/
structure IterOp where
  counts : Bool
  piece : Name
  lasting : Bool
  deriving BEq

/-- The method name of the operation. -/
def IterOp.method (op : IterOp) : Name :=
  (if op.counts then "$count" else "$first") ++ op.piece ++ (if op.lasting then lastingMark else "")

/-- The operation of the method name `m` (`IterOp.method`). -/
def IterOp.ofMethod (m : Name) : Option IterOp :=
  if !m.startsWith "$" then none else
  let (m, lasting) := match m.dropSuffix? lastingMark with
    | some m => (m.toString, true)
    | none => (m, false)
  loopedPieces.findSome? fun (piece, _) =>
    if m == "$count" ++ piece then some ⟨true, piece, lasting⟩
    else if m == "$first" ++ piece then some ⟨false, piece, lasting⟩ else none

/-- The parts that the operation counts or gives. -/
def IterOp.pieces (op : IterOp) : PieceOp := (loopedPieces.lookup op.piece).getD (.values false)

/-- The type of a part of the text. -/
def IterOp.part (op : IterOp) : Ty := op.pieces.part op.lasting

/-- The parameters of the operation and its result, and whether that is a view
of what the text shows. -/
def IterOp.params (op : IterOp) : List Param × Ty × Bool :=
  ([⟨.read, "self", .string⟩], if op.counts then .int else op.part, !op.counts && op.part == textSpan)

end MojoGrimoire.Check
