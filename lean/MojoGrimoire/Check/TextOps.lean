import MojoGrimoire.Core.Program
import MojoGrimoire.Core.TextView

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
that shows it in ASCII; the integer or the `Float64` that it spells; whether
it is made of line ends alone; whether a character starts at a byte of it; and
the text that a view of bytes spells, which `checked` bytes that spell none
make an error, or with a mark in the place of what spells none. The operand of
`character` is the number of one, which there may be none for. -/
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
  | isNewline
  | isBoundary
  | decode (checked : Bool)
  | decodeLossy
  | character
  deriving BEq

/-- The name of the operation that the prelude's function `f` is on its first
argument, as a method of a text that no program can write. -/
def textFunctionName (f : Name) : Name := "$" ++ f

/-- The keyword of the initializer of a `String` that puts a mark in the place
of the bytes that spell no text (`TextOp.decodeLossy`). -/
def lossyKeyword : Name := "from_utf8_lossy"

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
  | "isnewline" => some .isNewline
  | "is_codepoint_boundary" => some .isBoundary
  | "$unsafe_from_utf8" => some (.decode false)
  | "$from_utf8" => some (.decode true)
  | "$from_utf8_lossy" => some .decodeLossy
  | "$from_u32" => some .character
  | _ => none

/-- The type of what the operation reads: a text, the bytes of one, or the
number of a character. -/
def TextOp.operand : TextOp → Ty
  | .decode _ | .decodeLossy => byteSpan
  | .character => .num (.int .uint32)
  | _ => .string

/-- The parameters of the operation after the text that it reads, and its
result. -/
def TextOp.params : TextOp → List Param × Ty
  | .find .. => ([⟨.read, "substr", .string⟩, ⟨.read, "start", .int⟩], .struct "Optional[Int]")
  | .contains => ([⟨.read, "substr", .string⟩], .bool)
  | .isSpace | .isPrintable | .isNewline => ([], .bool)
  | .isBoundary => ([⟨.read, "index", .int⟩], .bool)
  | .countGraphemes | .ord => ([], .int)
  | .ascii | .decode _ | .decodeLossy => ([], .string)
  | .integer => ([⟨.read, "base", .int⟩], .int)
  | .float => ([], .num (.float .float64))
  | .character => ([], .struct "Optional[Codepoint]")

/-- The operation as a literal has it: its `find` takes no other text. -/
def TextOp.ofLiteral : TextOp → TextOp
  | .find last _ => .find last true
  | op => op

/-- Whether the operation can raise, on a `literal` or on any other text: a
literal has one codepoint for `ord`, which the program's text shows. -/
def TextOp.raises (op : TextOp) (literal : Bool) : Bool :=
  op == .integer || op == .float || op == .ord && !literal || op == .decode true

/-- Whether only a view of a text has the operation as a method. -/
def TextOp.onlyView : TextOp → Bool
  | .isNewline | .isBoundary => true
  | _ => false

/-- Whether a literal has the operation as a method of its own. -/
def TextOp.onLiteral : TextOp → Bool
  | .contains | .isSpace | .isPrintable | .countGraphemes | .character => false
  | op => !op.onlyView

/-- An operation on a `String` that changes it in place beside `+=` and
`write`: `append` puts one `character` at its end, and `reserve_bytes` asks for
room, which `reserve`s memory and changes no text. -/
inductive TextChange where
  | character
  | reserve
  deriving BEq

/-- The operation of the method name `m`. -/
def TextChange.ofMethod : Name → Option TextChange
  | "append" => some .character
  | "reserve_bytes" => some .reserve
  | _ => none

/-- The parameter of the operation after the text that it changes. -/
def TextChange.param : TextChange → Param
  | .character => ⟨.read, "codepoint", codepointTy⟩
  | .reserve => ⟨.read, "new_capacity_bytes", .int⟩

end MojoGrimoire.Check
