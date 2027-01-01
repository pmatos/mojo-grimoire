import MojoGrimoire.Core.Library

/-!
The logger of the library, `std.logger` (#2048), as declarations in the
language itself.

A `Logger` holds where it writes and what it writes first; the level is a
parameter, so what it does not write is known at compile time. The rule is in
`tests/sweep/logger/README.md`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The levels of messages, by name, and the number of each. -/
def logLevels : List (String × Nat) :=
  [("notset", 0), ("trace", 10), ("debug", 20), ("info", 30), ("warning", 40), ("error", 50), ("critical", 60)]

/-- `Level`: a number, and a name for each of `logLevels`. Its color is written only on a
terminal, which the output of a run here is not. -/
def levelSource : String :=
  let names := logLevels.map fun (x, n) => s!"    comptime {x} = Self({n})\n    comptime {x.toUpper} = Self({n})\n"
  let texts := logLevels.map fun (x, n) => s!"        if self._value == {n}: writer.write(\"{x}\")\n"
  let colors := [("trace", "green"), ("debug", "green"), ("info", "yellow"), ("warning", "blue"), ("error", "magenta"),
    ("critical", "red")].map fun (x, c) => s!"        if self == Self.{x}: return _LogColor(\"{c}\")\n"
  let order := [("eq", "=="), ("ne", "!="), ("lt", "<"), ("le", "<="), ("gt", ">"), ("ge", ">=")].map fun (m, op) =>
    s!"    def __{m}__(self, other: Self) -> Bool:\n        return self._value {op} other._value\n"
  "
@fieldwise_init
struct _LogColor(Equatable, ImplicitlyCopyable, Writable):
    var _name: StaticString
    def __eq__(self, other: Self) -> Bool:
        return self._name == other._name
    def write_to(self, mut writer: Some[Writer]):
        pass
    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(\"Color.\", self._name)

@fieldwise_init
struct Level(Comparable, ImplicitlyCopyable, Writable):
    var _value: Int
" ++ String.join (names ++ order) ++ "
    def write_to(self, mut writer: Some[Writer]):
" ++ String.join texts ++ "
    def color(self) -> _LogColor:
" ++ String.join colors ++ "        return _LogColor(\"none\")

    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(\"Level(_value=Int(\", self._value, \"))\")
"

/-- The method of `Logger` that writes a message at the level `x`, whose number is
`k`. Each value is written to the text of the message in turn, so what one prints itself
comes before the message. -/
def logMethod (x : String) (k : Nat) : String := s!"
    def {x}[*Ts: Writable](self, *values: *Ts, sep: StaticString = \" \", end: StaticString = \"\\n\", location: Optional[SourceLocation] = None):
        comptime if Self.level._value != 0 and Self.level._value <= {k}:
            var text = self._head(\"{x}::: \", location)
            comptime for i in range(Ts.length):
                comptime if i > 0:
                    text.write(sep)
                text.write(values[i])
            text.write(end)
            print(text, end=\"\", file=self._fd)
" ++ if x == "critical" then s!"        _outside(\"{Core.crashReport}a critical message\")\n" else ""

/-- `Logger`: where it writes, and what it writes first. -/
def loggerSource : String := "
struct Logger[level: Level = Level.notset](ImplicitlyCopyable):
    var _fd: BorrowedFileDescriptor[ImmStaticOrigin]
    var _prefix: String
    var _source_location: Bool

    def __init__(out self, fd: BorrowedFileDescriptor[ImmStaticOrigin] = BorrowedFileDescriptor[ImmStaticOrigin](unsafe_from_raw=RawFileDescriptor(1)), *, prefix: String = \"\", source_location: Bool = False):
        self._fd = fd
        self._prefix = prefix
        self._source_location = source_location

    def _head(self, name: String, location: Optional[SourceLocation]) -> String:
        var head = name if self._prefix == \"\" else self._prefix
        if self._source_location:
            if not location:
                _outside(\"the path of the file of the program\")
            head += \"[\" + String(location.value()) + \"] \"
        return head
" ++ String.join (logLevels.tail.map fun (x, k) => logMethod x k)

end MojoGrimoire.Parse
