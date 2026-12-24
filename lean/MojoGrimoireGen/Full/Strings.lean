import MojoGrimoireGen.Full.Keys
import MojoGrimoireGen.Full.State

/-!
The strings of the generator over the whole subset (#1866): their literals,
and the operations that give one or read one.

In an expression a string has the type `String` before anything is expected
of it, a place, a conversion `String(e)`, or an operation with such an
operand, since a bare literal has a type of its own, which holds its text. A
bare literal stands beside a string, which gives a string, or where a
declaration, an assignment, a parameter or a field expects one. The texts
are short or longer than the 23 bytes that a `String` holds in place, and
some have characters of several bytes, quotes and digits.

A string is folded into the checksum by a `print`, as a floating-point
number is. So that a loop does not double a text again and again, a string
from outside it is given there only texts that no other string goes into
(`valueFor`).
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- The texts of the literals. -/
def texts : List String :=
  ["", "a", "Bc", "xyz ", "0", "12", "-7", "é", "日本", "it's", "\"q\"", "\\", "UP", "low", "aXa", "aaa",
   "a text of more than 23 bytes", "un texte plus long, à é et ü"]

/-- A bare string literal. -/
def textLit : G Expr := do pure (.str (← pick texts "a"))

/-- The conversion `String(e)`. -/
def toText (e : Expr) : Expr := .call "String" [e]

/-- A string literal of the type `String`. -/
def typedText : G Expr := do pure (toText (← textLit))

/-- A small count for `s * n`: a negative one gives the empty text. -/
def repeatCount : G Expr := do pure (.int (((← below 5) : Int) - 1))

/-- The methods without arguments that give a string another one. -/
def textMaps : List Name := ["upper", "lower"]

/-- The methods without arguments that test a string. -/
def textTests : List Name := ["isupper", "islower", "is_ascii_digit"]

/-- The methods without arguments that count in a string. -/
def textCounts : List Name := ["byte_length", "count_codepoints"]

/-- The methods that pad a string to a width. -/
def textPads : List Name := ["ascii_rjust", "ascii_ljust", "ascii_center"]

end MojoGrimoireGen.Full
