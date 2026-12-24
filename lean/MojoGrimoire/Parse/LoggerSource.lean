import MojoGrimoire.Core.Library
import MojoGrimoire.Parse.Lexer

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

/-- `Level`: a number, and a name for each of `logLevels`. -/
def levelSource : String :=
  let names := logLevels.map fun (x, n) => s!"    comptime {x} = Self({n})\n    comptime {x.toUpper} = Self({n})\n"
  let texts := logLevels.map fun (x, n) => s!"        if self._value == {n}: writer.write(\"{x}\")\n"
  let order := [("eq", "=="), ("ne", "!="), ("lt", "<"), ("le", "<="), ("gt", ">"), ("ge", ">=")].map fun (m, op) =>
    s!"    def __{m}__(self, other: Self) -> Bool:\n        return self._value {op} other._value\n"
  "
@fieldwise_init
struct Level(Comparable, ImplicitlyCopyable, Writable):
    var _value: Int
" ++ String.join (names ++ order) ++ "
    def write_to(self, mut writer: Some[Writer]):
" ++ String.join texts ++ "
    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(\"Level(_value=Int(\", self._value, \"))\")
"

/-- The method of `Logger` that writes `n` values at the level `x`, whose number
is `k`, by the name `f`. A file that asks about places can give it one. -/
def logMethod (f x : String) (k n : Nat) (places : Bool) : String :=
  let ks := List.range n
  let types := ", ".intercalate (ks.map fun i => s!"T{i}: Writable")
  let values := String.join (ks.map fun i => s!"a{i}: T{i}, ")
  let written := ", sep, ".intercalate (ks.map fun i => s!"a{i}")
  let place := if places then ", location: Optional[SourceLocation] = None" else ""
  let brackets := if n == 0 then "" else s!"[{types}]"
  s!"
    def {f}{brackets}(self, {values}*, sep: StaticString = \" \", end: StaticString = \"\\n\"{place}):
        comptime if Self.level._value != 0 and Self.level._value <= {k}:
            print(self._head(\"{x}::: \"), {written}{if n == 0 then "" else ", "}end, sep=\"\", end=\"\", file=self._fd)
" ++ if x == "critical" then s!"        _outside(\"{Core.crashReport}a critical message\")\n" else ""

/-- The name of the method for the level `x` that takes `n` values, in a program
whose calls of it have the numbers `counts` of values: one of its own for each
number but the first. -/
def logName (counts : List Nat) (x : String) (n : Nat) : String :=
  if counts.head? == some n || !counts.contains n then x else s!"_log{n}{x}"

/-- `Logger` for a program whose calls of the method for each level have the
numbers `counts` of values, and that gives places if `places` holds. -/
def loggerSource (counts : String → List Nat) (places : Bool) : String := "
struct Logger[level: Level = Level.notset](ImplicitlyCopyable):
    var _fd: BorrowedFileDescriptor
    var _prefix: String
    var _source_location: Bool

    def __init__(out self, fd: BorrowedFileDescriptor = BorrowedFileDescriptor(1), *, prefix: String = \"\", source_location: Bool = False):
        self._fd = fd
        self._prefix = prefix
        self._source_location = source_location

    def _head(self, name: String) -> String:
        if self._source_location:
            _outside(\"the path of the file of the program\")
        if self._prefix == \"\":
            return name
        return self._prefix
" ++ String.join (logLevels.tail.flatMap fun (x, k) => (counts x).map fun n => logMethod (logName (counts x) x n) x k n places)

end MojoGrimoire.Parse
