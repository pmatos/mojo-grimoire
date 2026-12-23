import MojoGrimoire.Core.TextView
import MojoGrimoire.Parse.Library

/-!
The type `StaticString` (#1820), declared by its text: a value that holds the
text of a literal. The operations on it are those of the text that it holds
(`MojoGrimoire.Parse.textOf`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The text of a literal as a value. -/
def staticSource : String := "
@fieldwise_init
struct StaticString(ImplicitlyCopyable, Writable, Hashable, Equatable, Boolable, Defaultable, IntableRaising,
        FloatableRaising):
    var _text: String

    def write_to(self, mut writer: String):
        writer.write(self._text)

    def __bool__(self) -> Bool:
        return self._text.__bool__()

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

end MojoGrimoire.Parse
