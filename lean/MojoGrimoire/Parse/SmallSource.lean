import MojoGrimoire.Core.Library
import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Parse.Lexer
import MojoGrimoire.Parse.NumericSource

/-!
The small functions and constants of the library (#2079), as declarations in
the language itself.

Each has an ordinary declaration that does what the compiler was seen to do
(`tests/sweep/library-names/README.md`). Some calls become other expressions
before the program is parsed (`smallCalls`); what is left of them has the
error that the compiler gives, which their declaration here holds.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- `debug_assert`, whose condition is a value or a function that gives one. It is
off in an ordinary build, and calls no function then; one that is on and fails
stops the program with a text that names the file. -/
def debugAssertSource : String :=
  let one (params args test : String) := s!"
def debug_assert[{params}]({args}):
    comptime assert assert_mode == \"none\" or assert_mode == \"safe\"
    comptime if assert_mode == \"safe\":
        if not {test}:
            _outside(\"{crashReport}a `debug_assert` that fails\")
"
  let mode := "assert_mode: StaticString = \"none\""
  let messages := ", *messages: *Ts, location: Optional[SourceLocation] = None"
  let form (cond condition test : String) :=
    one (cond ++ mode ++ ", *Ts: Writable, cpu_only: Bool = False") (condition ++ messages) test
  let short (args : String) := one (mode ++ ", cpu_only: Bool = False") args "cond"
  form "Cond: def() -> Bool, " "cond: Cond" "cond()" ++ form "" "cond: Bool" "cond" ++
    short "cond: Bool" ++ short "cond: Bool, message: StaticString"

/-- The place of a call: its line, its column and its file. The file of a place in
the program, for which `?` stands, depends on where the program is. -/
def locationSource : String := "
struct SourceLocation(ImplicitlyCopyable, Writable):
    var _line: Int
    var _col: Int
    var _file_name: StaticString

    def __init__(out self, line: Int, col: Int, file_name: StaticString):
        self._line = line
        self._col = col
        self._file_name = file_name

    def line(self) -> Int:
        return self._line

    def column(self) -> Int:
        return self._col

    def file_name(self) -> StaticString:
        if self._file_name == \"?\":
            _outside(\"the path of the file of the program\")
        return self._file_name

    def prefix[T: Writable](self, msg: T) -> String:
        return String(\"At \", self, \": \", msg)

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self.file_name(), \":\", self._line, \":\", self._col)

def source_location(line: Int, column: Int) -> SourceLocation:
    if line == 0:
        return SourceLocation(0, 0, \"<unknown location in parameter context>\")
    return SourceLocation(line, column, \"?\")
"

/-- The text of the name `x` of `smallNames`. -/
def smallSource (x : Name) : String :=
  if let some text := numericSources.lookup x then text else match x with
  | "debug_assert" => debugAssertSource
  | "breakpoint" => s!"
def breakpoint():
    _outside(\"{crashReport}a breakpoint\")
"
  | "abort" => String.join <| ["()", "(message: String)", "[*, prefix: StaticString](message: String)"].map fun ps => s!"
def abort{ps} -> Never:
    _outside(\"{crashReport}an `abort`\")
    while True:
        pass
"
  | "InlineLevel" => "
@fieldwise_init
struct InlineLevel(TrivialRegisterPassable, Equatable):
    var _value: Int
    comptime automatic = Self(0)
    comptime always = Self(1)
    comptime nodebug = Self(2)
    comptime never = Self(3)
"
  | "platform_map" => "
def platform_map[operation: StaticString = \"\"]():
    comptime assert False
"
  | "get_defined_string" => "
def get_defined_string[name: StaticString]() -> StaticString:
    comptime assert False
    return \"\"

def get_defined_string[name: StaticString, default: StaticString]() -> StaticString:
    return default
"
  | "optimization_level" => "
@fieldwise_init
struct _OptimizationLevel(ImplicitlyCopyable, Intable, Writable):
    comptime level = 3

    def __int__(self) -> Int:
        return 3

    def write_to(self, mut writer: Some[Writer]):
        writer.write(3)

comptime optimization_level = _OptimizationLevel()
"
  | "debug_level" => "
@fieldwise_init
struct _DebugLevel(ImplicitlyCopyable, Writable):
    comptime level: StaticString = \"none\"

    def write_to(self, mut writer: Some[Writer]):
        writer.write(\"none\")

comptime debug_level = _DebugLevel()
"
  | "sanitize_address" => "
comptime sanitize_address = False
"
  | "global_constant" => "
def _globalConstant():
    pass
"
  | "SourceLocation" | "source_location" => locationSource
  | "default_level" | "DEFAULT_LEVEL" => s!"
comptime {x} = Level.notset
"
  | "sep" | "dir_separator" => s!"
comptime {x}: StaticString = \"/\"
"
  | _ => ""

/-- The types that a text of the library declares beside a name that a program
asks for. -/
def besideTypes : List Name := ["SourceLocation", "Level"]

/-- The tokens of a text of `smallSource`, for a program that asks for the names
`asked`, with the names that no program can write: those of `besideTypes` that
it does not ask for, `source_location`, and others that start with `_`. A call of `_outside` stops the program, since
what it does then is outside the subset. -/
def smallTokens (asked : List Name) (toks : List Token) : List Token :=
  (toks.zip (toks.drop 1 ++ [⟨.newline, 0⟩])).map fun (t, after) => match t.tok with
    | .ident x =>
      let hidden := x == "BorrowedFileDescriptor" || besideTypes.contains x && !asked.contains x
      if hidden then { t with tok := .ident (appliedName x []) }
      else if x == "source_location" && after.tok == .sym "(" && !asked.contains x then { t with tok := .ident ("$" ++ x) }
      else if ["_outside", "_globalConstant", "_move_at", "_swap_at"].contains x || ["_log", "_random", "_philox"].any (x.startsWith ·) then
        { t with tok := .ident ("$" ++ (x.drop 1).toString) }
      else t
    | _ => t

end MojoGrimoire.Parse
