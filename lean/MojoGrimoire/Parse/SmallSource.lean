import MojoGrimoire.Core.AtomicRules
import MojoGrimoire.Core.Library
import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Parse.Lexer
import MojoGrimoire.Parse.DynamicSource
import MojoGrimoire.Parse.NumericSource
import MojoGrimoire.Parse.ComplexSource
import MojoGrimoire.Parse.BaseSource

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

/-- `is_trivially_copyable` and its like for the trait `k`: a constant that asks whether a type
has a trait that no program can name (`MojoGrimoire.Comptime.triviallyTraits`). -/
def triviallySource (k : String) : String := "
trait _trivially" ++ k ++ "(" ++ k ++ "):
    pass

comptime is_trivially_" ++ k.toLower ++ "[T: AnyType]: Bool = conforms_to(T, _trivially" ++ k ++ ")
"

/-- The place of a call: its line, its column and its file. The file of a place in
the program, for which `?.mojo` stands, depends on where the program is. -/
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
        if self._line < 0:
            _outside(\"the place of the call of a function that is not always inlined\")
        return self._line

    def column(self) -> Int:
        if self._line < 0:
            _outside(\"the place of the call of a function that is not always inlined\")
        return self._col

    def file_name(self) -> StaticString:
        if self._line < 0:
            _outside(\"the place of the call of a function that is not always inlined\")
        return self._file_name

    def prefix[T: Writable](self, msg: T) -> String:
        return String(\"At \", self, \": \", msg)

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self.file_name(), \":\", self.line(), \":\", self.column())

def source_location(line: Int, column: Int) -> SourceLocation:
    if line == 0 and column == 1:
        return SourceLocation(-1, -1, \"?.mojo\")
    if line == 0:
        return SourceLocation(0, 0, \"<unknown location in parameter context>\")
    return SourceLocation(line, column, \"?.mojo\")
"

/-- The text of the name `x` of `smallNames`, for a program that `names` some words. -/
def smallSource (names : Name → Bool) (x : Name) : String :=
  if let some text := numericSources.lookup x <|> complexShortNames.lookup x <|> baseSources.lookup x then text else
  if x == complexAbs then complexAbsSource else match x with
  | "debug_assert" => debugAssertSource
  | "breakpoint" => s!"
def breakpoint():
    _outside(\"{crashReport}a breakpoint\")
"
  | "abort" => String.join <| ["()", "(message: String)", "[*, prefix: StaticString](message: String)"].map fun ps => s!"
def abort{ps} -> Never:{if ps == "()" then "" else "
    _ = String(message)"}
    _outside(\"{crashReport}an `abort`\")
    while True:
        pass
"
  | "getuid" => "
def getuid() -> Int:
    return 0
"
  | "StackTrace" => "
struct StackTrace(ImplicitlyCopyable, Writable):
    var _data: Int
    def __init__(out self, *, unsafe_from_raw_pointer: Int):
        self._data = unsafe_from_raw_pointer
    @staticmethod
    def collect_if_enabled(depth: Int = 0) -> Optional[StackTrace]:
        return None
    def write_to(self, mut writer: Some[Writer]):
        writer.write(\"\")
"
  | "PathLike" => "
trait PathLike:
    def __fspath__(self) -> String:
        ...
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
def platform_map[operation: StaticString = \"\", *, linux: Int = 0, macos: Int = 0]():
    comptime assert False
"
  | "is_trivially_copyable" => triviallySource "Copyable"
  | "is_trivially_movable" => triviallySource "Movable"
  | "is_trivially_deinitable" => triviallySource "Deinitable"
  -- A question to the machine that runs the program, as one to its clock, so no
  -- compile-time code can ask it. The machine here has one processor.
  | "num_logical_cores" | "num_physical_cores" | "num_performance_cores" => s!"
def {x}() -> Int:
    _ = perf_counter_ns()
    return 1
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
  | _ => if dynamicNames.contains x then dynamicSource names x else ""

/-- The types that a text of the library declares beside a name that a program
asks for. -/
def besideTypes : List Name := ["SourceLocation", "Level", "OwnedDLHandle"]

/-- The name `x` of a text of the library as one that no program writes: between backquotes, with
words that say where it is from. -/
def unwrittenName (x : Name) : Name := quotedName (x ++ " of the library")

/-- The types of the texts of locks (`MojoGrimoire.Parse.lockSource`), one of which no program can import. -/
def lockTypes : List Name := "SysMutex" :: spinLockNames ++ mutexNames

/-- The name of the type `x` of `lockTypes` in a program that does not ask for it. No program can write it: a name
between backticks ends before the end of its line. -/
def hiddenLock (x : Name) : Name := s!"`{x}{Name.hidden '\n'}`"

/-- The tokens of a text of `smallSource`, for a program that asks for the names
`asked`, with the names that no program can write: those of `besideTypes` and `besideDynamic` that
it does not ask for, `source_location`, and others that start with `_`. Those of `propertyNames` that
still end in `_` (`propertySources`) have an `unwrittenName`, and so do the functions beside them. A call of `_outside` stops the program, since
what it does then is outside the subset. -/
def smallTokens (asked : List Name) (toks : List Token) : List Token :=
  (toks.zip (toks.drop 1 ++ [⟨.newline, 0⟩])).map fun (t, after) => match t.tok with
    | .ident x =>
      let hidden := besideTypes.contains x && !asked.contains x
      if hidden then { t with tok := .ident (appliedName x []) }
      else if x == "ComplexSIMD" then { t with tok := .ident (complexStruct asked) }
      else if lockTypes.contains x && !asked.contains x then { t with tok := .ident (hiddenLock x) }
      else if besideDynamic.contains x && !asked.contains x then { t with tok := .ident (Name.ofLibrary x) }
      else if x == "source_location" && after.tok == .sym "(" && !asked.contains x then { t with tok := .ident ("$" ++ x) }
      else if ["_outside", "_globalConstant", "_move_at", "_swap_at"].contains x || ["_log", "_random", "_philox", "_complex", "_library"].any (x.startsWith ·) then
        { t with tok := .ident ("$" ++ (x.drop 1).toString) }
      -- A trait is declared as a struct is, which no `$` starts (`StructDecl.sourceSyntax`).
      else if x.startsWith "_trivially" then { t with tok := .ident ("`" ++ (x.drop 1).toString) }
      else if x.startsWith "_strategyOf" || x.endsWith "_" && propertyNames.contains (x.dropEnd 1).toString then { t with tok := .ident (unwrittenName x) }
      else t
    | _ => t

end MojoGrimoire.Parse
