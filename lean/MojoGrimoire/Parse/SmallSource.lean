import MojoGrimoire.Core.Library
import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Parse.Lexer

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

/-- `debug_assert` with `n` messages. It is off in an ordinary build; one that is
on and fails stops the program with a text that names the file. -/
def debugAssertSource (n : Nat) : String :=
  let name (k : Nat) := if k == 0 then "message" else s!"message{k}"
  let types := String.join ((List.range n).map fun k => s!"T{k}: Writable, ")
  let messages := String.join ((List.range n).map fun k => s!", {name k}: T{k}")
  s!"
def debug_assert[{types}{if n == 0 then "" else "//, "}assert_mode: StaticString = \"none\", cpu_only: Bool = False](cond: Bool{messages}):
    comptime assert assert_mode == \"none\" or assert_mode == \"safe\"
    comptime if assert_mode == \"safe\":
        if not cond:
            _outside(\"{crashReport}a `debug_assert` that fails\")
"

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

/-- The text of the name `x` of `smallNames` for a program that calls
`debug_assert` with the numbers `ns` of messages. -/
def smallSource (ns : List Nat) (x : Name) : String :=
  if randomNames.contains x then "" else match x with
  | "debug_assert" => String.join (ns.map debugAssertSource)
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
  | "CallingConvention" => "
@fieldwise_init
struct CallingConvention(TrivialRegisterPassable, Equatable):
    var _value: Int
    var _unused: Int
    comptime mojo = Self(0, 0)
    comptime c = Self(1, 0)
"
  | "PrefetchOptions" => "
@fieldwise_init
struct PrefetchOptions(TrivialRegisterPassable):
    var _writes: Int
    var _near: Int
    var _data: Int

    def __init__(out self):
        self = Self(0, 3, 1)
" ++ String.join ([("for_read", "0, self._near, self._data"), ("for_write", "1, self._near, self._data"),
      ("no_locality", "self._writes, 0, self._data"), ("low_locality", "self._writes, 1, self._data"),
      ("medium_locality", "self._writes, 2, self._data"), ("high_locality", "self._writes, 3, self._data"),
      ("to_data_cache", "self._writes, self._near, 1"), ("to_instruction_cache", "self._writes, self._near, 0")].map
    fun (m, fields) => s!"
    def {m}(self) -> Self:
        return Self({fields})
")
  | "time_function" => String.join <| ["", " raises"].map fun raises => s!"
def time_function[F: def(){raises} -> None](func: F){raises} -> Int:
    var start = perf_counter_ns()
    func()
    return Int(perf_counter_ns() - start)
"
  | "Ordering" => "
@fieldwise_init
struct Ordering(TrivialRegisterPassable, Equatable, Hashable, Writable):
    var _number: Int
    var _unused: Int
" ++ String.join (orderings.map fun (x, k) => s!"    comptime {x} = Self({k}, 0)\n") ++ "
    def write_to(self, mut writer: Some[Writer]):
" ++ String.join (orderings.map fun (x, k) => s!"        if self._number == {k}:\n            writer.write(\"{x}\")\n") ++ "
    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(\"Ordering.\", self)
"
  | "AddressSpace" => "
struct AddressSpace(TrivialRegisterPassable, Equatable, Intable, Writable):
    var _value: SIMDLength

    def __init__(out self, value: Int):
        self._value = SIMDLength(value)

    comptime GENERIC = Self(0)
    comptime GLOBAL = Self(1)
    comptime SHARED = Self(3)
    comptime CONSTANT = Self(4)
    comptime LOCAL = Self(5)
    comptime generic = Self(0)
    comptime `global` = Self(1)
    comptime shared = Self(3)
    comptime constant = Self(4)
    comptime local = Self(5)

    def __int__(self) -> Int:
        return Int(self._value)

    def value(self) -> SIMDLength:
        return self._value

    def write_to(self, mut writer: Some[Writer]):
        var v = Int(self._value)
        if v == 0:
            writer.write(\"AddressSpace.generic\")
        elif v == 1:
            writer.write(\"AddressSpace.global\")
        elif v == 3:
            writer.write(\"AddressSpace.shared\")
        elif v == 4:
            writer.write(\"AddressSpace.constant\")
        elif v == 5:
            writer.write(\"AddressSpace.local\")
        else:
            writer.write(\"AddressSpace(\", v, \")\")

    def write_repr_to(self, mut writer: Some[Writer]):
        self.write_to(writer)
"
  | "OriginSet" => "
struct OriginSet(TrivialRegisterPassable):
    pass
"
  | "RawFileDescriptor" => "
struct RawFileDescriptor(TrivialRegisterPassable):
    var _value: Int

    def __init__(out self, value: Int = 0):
        self._value = value
"
  | "get_defined_string" => "
def get_defined_string[name: StaticString]() -> StaticString:
    comptime assert False
    return \"\"

def get_defined_string[name: StaticString, default: StaticString]() -> StaticString:
    return default
"
  | "get_defined_dtype" => "
def get_defined_dtype[name: StaticString, default: DType]() -> DType:
    return default
"
  -- What is left is a call that its declaration refuses or that has no value
  -- for Linux (`platformValue`).
  | "platform_map" => "
def platform_map[operation: StaticString = \"\", *, linux: Int = 0, macos: Int = 0]() -> Int:
    comptime assert False
    return 0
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
  | "Level" | "Logger" => ""
  | "default_level" | "DEFAULT_LEVEL" => s!"
comptime {x} = Level.notset
"
  | "sep" | "dir_separator" => s!"
comptime {x}: StaticString = \"/\"
"
  | "get_function_name" | "get_linkage_name" => ""
  | x => s!"
def {x}[number: Bool]() -> Float64:
    comptime assert number
    return 0
"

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
      else if ["_outside", "_globalConstant"].contains x || ["_log", "_random", "_philox"].any (x.startsWith ·) then
        { t with tok := .ident ("$" ++ (x.drop 1).toString) }
      else t
    | _ => t

/-- The numbers of messages for which the tokens `toks` may call
`debug_assert`: every number up to the most arguments of a call. -/
def messageCounts (toks : List Token) : List Nat :=
  let rec go (inside : Option (Nat × Nat)) (most : Nat) : List Token → Nat
    | [] => most
    | t :: ts =>
      let opens := [.sym "(", .sym "[", .sym "{"].contains t.tok
      let closes := [.sym ")", .sym "]", .sym "}"].contains t.tok
      match inside with
      | none => go (if t.tok == .ident "debug_assert" then some (0, 0) else none) most ts
      | some (depth, commas) =>
        let depth := if opens then depth + 1 else if closes then depth - 1 else depth
        let commas := if t.tok == .sym "," && depth == 1 then commas + 1 else commas
        let after := ts.head?.map (·.tok)
        if depth == 0 && !(closes && after == some (.sym "(")) then go none (max most commas) ts
        else go (some (depth, if closes && depth == 0 then 0 else commas)) most ts
  List.range (go none 0 toks + 1)

end MojoGrimoire.Parse
