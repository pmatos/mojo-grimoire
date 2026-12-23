import MojoGrimoire.Core.Program

/-!
The operations on a text that `String` has beside its first ones (#1820):
where another text occurs in it, what it is made of, and the numbers that it
spells. The functions `ord`, `ascii`, `atol` and `atof` of the prelude are
operations on their first argument here, under names that no program can
write.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- An operation on a text that takes it `read` and gives a value of its own:
`find`, or `rfind` when `last`, which looks for a literal alone when `static`; the tests of what the text is made of; the
number of its grapheme clusters; the number of its one codepoint; the text
that shows it in ASCII; and the integer or the `Float64` that it spells. -/
inductive TextOp where
  | find (last : Bool) (static : Bool)
  | contains
  | isSpace
  | isPrintable
  | countGraphemes
  | ord
  | ascii
  | integer
  | float
  deriving BEq

/-- The name of the operation that the prelude's function `f` is on its first
argument, as a method of a text that no program can write. -/
def textFunctionName (f : Name) : Name := "$" ++ f

/-- The operation of the method name `m`. -/
def TextOp.ofMethod : Name → Option TextOp
  | "find" => some (.find false false)
  | "rfind" => some (.find true false)
  | "__contains__" => some .contains
  | "is_ascii_whitespace" => some .isSpace
  | "is_ascii_printable" => some .isPrintable
  | "count_graphemes" => some .countGraphemes
  | "$ord" => some .ord
  | "$ascii" => some .ascii
  | "$atol" => some .integer
  | "__float__" | "$atof" => some .float
  | _ => none

/-- The parameters of the operation after the text that it reads, and its
result. -/
def TextOp.params : TextOp → List Param × Ty
  | .find .. => ([⟨.read, "substr", .string⟩, ⟨.read, "start", .int⟩], .struct "Optional[Int]")
  | .contains => ([⟨.read, "substr", .string⟩], .bool)
  | .isSpace | .isPrintable => ([], .bool)
  | .countGraphemes | .ord => ([], .int)
  | .ascii => ([], .string)
  | .integer => ([⟨.read, "base", .int⟩], .int)
  | .float => ([], .num (.float .float64))

/-- The operation as a literal has it: its `find` takes no other text. -/
def TextOp.ofLiteral : TextOp → TextOp
  | .find last _ => .find last true
  | op => op

/-- Whether the operation can raise, on a `literal` or on any other text: a
literal has one codepoint for `ord`, which the program's text shows. -/
def TextOp.raises (op : TextOp) (literal : Bool) : Bool :=
  op == .integer || op == .float || op == .ord && !literal

/-- Whether a literal has the operation as a method of its own. -/
def TextOp.onLiteral : TextOp → Bool
  | .contains | .isSpace | .isPrintable | .countGraphemes => false
  | _ => true

end MojoGrimoire.Check
