import MojoGrimoire.Check.TextViewOps

/-!
The operations that cut a text into a list of views of its parts (#1820):
`split`, `splitlines`, and the parts that a loop over a text visits.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- An operation that gives the parts of a text in a list: those between the
occurrences of a separator when `sep`, or between runs of whitespace, with at
most as many cuts as an argument says when `max`; its lines; every codepoint
or grapheme cluster, the last one first when `back`; and the values of its
codepoints or, when `bytes`, of its bytes. -/
inductive PieceOp where
  | split (sep max : Bool)
  | lines
  | units (unit : TextUnit) (back : Bool)
  | values (bytes : Bool)
  deriving BEq

/-- The name of the form of `split` that takes a separator when `sep` and a
limit when `max`. -/
def splitMethod (sep max : Bool) : Name :=
  "split$" ++ (if sep then "s" else "") ++ (if max then "m" else "")

/-- The methods that give an iterator over the parts of a text. The model
has them as what a loop goes over, by the name with a `$` in front. -/
def loopedPieces : List (Name × PieceOp) :=
  [("codepoint_slices", .units .codepoint false), ("codepoint_slices_reversed", .units .codepoint true),
   ("graphemes", .units .grapheme false), ("graphemes_reversed", .units .grapheme true),
   ("codepoints", .values false), ("bytes", .values true)]

/-- Whether the method `m` of a text gives an iterator over its parts, `s.codepoints()`. -/
def givesParts (m : Name) : Bool := m == "grapheme_indices" || loopedPieces.any (·.1 == m)

/-- The name of the operation that gives the parts that a loop over a text
itself visits, its grapheme clusters. -/
def textLoop : Name := "$graphemes"

/-- What ends the name of the operation when its parts are parts of a
literal, which hold no reference to a place of the program. -/
def lastingMark : String := "$static"

/-- The operation of the method name `m`. -/
def PieceOp.ofMethod (m : Name) : Option PieceOp :=
  match m with
  | "split$" => some (.split false false)
  | "split$s" => some (.split true false)
  | "split$m" => some (.split false true)
  | "split$sm" => some (.split true true)
  | "splitlines" => some .lines
  | m => (loopedPieces.find? fun (x, _) => "$" ++ x == m).map (·.2)

/-- The parameters of the operation after the text. -/
def PieceOp.params : PieceOp → List Param
  | .split sep max =>
    (if sep then [⟨.read, "sep", .string⟩] else []) ++ (if max then [⟨.read, "maxsplit", .int⟩] else [])
  | .lines => [⟨.read, "keepends", .bool⟩]
  | .units .. | .values _ => []

/-- The type of a part that the operation gives: a view of the text, a
`StaticString` when the text never dies (`lasting`), or a value. -/
def PieceOp.part (lasting : Bool) : PieceOp → Ty
  | .values bytes => if bytes then .num (.int .uint8) else codepointTy
  | _ => if lasting then staticText else textSpan

end MojoGrimoire.Check
