import MojoGrimoire.Check.NumberCalls
import MojoGrimoire.Core.TextTemplate
import MojoGrimoire.Core.TextView
import MojoGrimoire.Parse.Library

/-!
The types `StaticString` and `Codepoint` (#1820), each declared by its text.
A `StaticString` is a value that holds the text of a literal. The operations
on it are those of the text that it holds (`MojoGrimoire.Parse.textOf`). A
`Codepoint` holds the number of a character.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The text of a literal as a value. -/
def staticSource : String := "
@fieldwise_init
struct StaticString(ImplicitlyCopyable, Writable, Hashable, Equatable, Boolable, Defaultable, IntableRaising,
        FloatableRaising):
    var _text: String

    def write_to(self, mut writer: Some[Writer]):
        writer.write_string(self._text)

    def __bool__(self) -> Bool:
        return self._text.__bool__()

    def __int__(self) raises -> Int:
        return Int(self._text)

    def __float__(self) raises -> Float64:
        return Float64(self._text)

    def __eq__(self, other: StaticString) -> Bool:
        return self._text == other._text

    def __ne__(self, other: StaticString) -> Bool:
        return self._text != other._text

    def __lt__(self, other: StaticString) -> Bool:
        return self._text < other._text

    def __le__(self, other: StaticString) -> Bool:
        return self._text <= other._text

    def __gt__(self, other: StaticString) -> Bool:
        return self._text > other._text

    def __ge__(self, other: StaticString) -> Bool:
        return self._text >= other._text
"

/-- The struct that `StaticString` is. -/
def staticDecl : Option StructDecl :=
  fromSource [("StaticString", staticText)] [] staticSource

/-- The number of a character as a value. `Chr` stands for the text of the
character that a number names. -/
def codepointSource : String := "
struct Codepoint(ImplicitlyCopyable, Writable, Comparable, Intable):
    var _code: UInt32

    def __init__(out self, code: UInt32):
        self._code = code

    def __int__(self) -> Int:
        return Int(self._code)

    def to_u32(self) -> UInt32:
        return self._code

    def write_to(self, mut writer: Some[Writer]):
        writer._writeOne(Chr(Int(self._code)))

    def write_repr_to(self, mut writer: Some[Writer]):
        writer._writeOne(\"Codepoint(\")
        writer._writeOne(self._code)
        writer._writeOne(\")\")

    def utf8_byte_length(self) -> Int:
        if self._code < 0x80:
            return 1
        if self._code < 0x800:
            return 2
        if self._code < 0x10000:
            return 3
        return 4

    def is_ascii(self) -> Bool:
        return self._code < 128

    def is_ascii_digit(self) -> Bool:
        return self._code >= 48 and self._code <= 57

    def is_ascii_upper(self) -> Bool:
        return self._code >= 65 and self._code <= 90

    def is_ascii_lower(self) -> Bool:
        return self._code >= 97 and self._code <= 122

    def is_ascii_printable(self) -> Bool:
        return self._code >= 32 and self._code <= 126

    def is_posix_space(self) -> Bool:
        return self._code == 32 or self._code >= 9 and self._code <= 13 or self._code >= 28 and self._code <= 30

    def is_python_space(self) -> Bool:
        return self.is_posix_space() or self._code == 0x85 or self._code == 0x2028 or self._code == 0x2029

    def __eq__(self, other: Codepoint) -> Bool:
        return self._code == other._code

    def __ne__(self, other: Codepoint) -> Bool:
        return self._code != other._code

    def __lt__(self, other: Codepoint) -> Bool:
        return self._code < other._code

    def __le__(self, other: Codepoint) -> Bool:
        return self._code <= other._code

    def __gt__(self, other: Codepoint) -> Bool:
        return self._code > other._code

    def __ge__(self, other: Codepoint) -> Bool:
        return self._code >= other._code
"

/-- The struct that `Codepoint` is. -/
def codepointDecl : Option StructDecl :=
  fromSource [("Codepoint", codepointTy), ("Chr", .struct (MojoGrimoire.Check.numberCallee "chr" (.int .int)))] []
    codepointSource

/-- A t-string that is a value, which holds its text, and one that a variable
holds, which holds nothing: what it writes is in variables. -/
def templateSource (held : Bool) : String := if held then "
struct TString(Movable, Writable):
    def __init__(out self):
        pass

    def write_to(self, mut writer: Some[Writer]):
        pass
" else "
struct TString(Movable, Writable):
    var _text: String

    def __init__(out self, text: String):
        self._text = text

    def write_to(self, mut writer: Some[Writer]):
        writer._writeOne(self._text)
"

/-- The declaration of the type of t-strings named `s`. -/
def templateDecl (s : Name) : Option StructDecl :=
  fromSource [("TString", .struct s)] [] (templateSource !(isTemplateValue s))

end MojoGrimoire.Parse
