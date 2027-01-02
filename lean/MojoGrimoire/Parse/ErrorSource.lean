import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Program
import MojoGrimoire.Core.TypeText

/-!
The library's type for an operation on files that failed, `IOError`, and the
kinds of these errors, `IOErrorKind` (#1918), in the language itself, with the
operations that raise one. And its types for a value that is missing: `DictKeyError`,
`EmptyDictError` and `EmptyOptionalError`.

What surrounds a run gives an error as a text. An operation of the library that
raises an `IOError` makes it from that text, which tells the rest
(`MojoGrimoire.Core.errorShown`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The kinds of errors, and the errors. A program can make no `IOError`, and can
ask one only for its kind. -/
def ioErrorSource : String := "
enum IOErrorKind(ImplicitlyCopyable, Equatable, Hashable, Writable):
    case not_found
    case permission_denied
    case already_exists
    case invalid_input
    case invalid_data
    case interrupted
    case would_block
    case timed_out
    case uncategorized

struct IOError(ImplicitlyCopyable, Movable, Writable):
    var _text: String
    var _kind: IOErrorKind

    def __init__(out self, _text: String, _kind: IOErrorKind):
        self._text = _text
        self._kind = _kind

    def kind(self) -> IOErrorKind:
        return self._kind

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self._text)

    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(_errorShown(self._text, String(self._kind)))

def _errorKindOf(code: Int) -> IOErrorKind:
    if code == 2:
        return IOErrorKind.not_found
    if code == 1 or code == 13:
        return IOErrorKind.permission_denied
    if code == 17:
        return IOErrorKind.already_exists
    if code == 22:
        return IOErrorKind.invalid_input
    if code == 84:
        return IOErrorKind.invalid_data
    return IOErrorKind.uncategorized

def _ioError(e: Error) -> IOError:
    var text = String(e)
    return IOError(text, _errorKindOf(_errorCode(text)))
"

/-- The generic types of the errors that say only that a value is missing (#1918):
a key of a dictionary, or what an optional value holds. -/
def emptyErrors : List Name := ["DictKeyError", "EmptyOptionalError"]

/-- The modules of the library that declare its types of errors, those of files and
paths, and its small types without parameters, by the name of the type. -/
def typeModules : List (Name × String) :=
  [("DictKeyError", "std.collections.dict"), ("EmptyDictError", "std.collections.dict"),
   ("EmptyOptionalError", "std.collections.optional"), ("IOError", "std.io.error"), ("IOErrorKind", "std.io.error"),
   ("StopIteration", "std.iter.__init__"), ("StackTrace", "std.builtin.error"),
   ("InlineLevel", "std.builtin.inline_level"), ("CallingConvention", "std.builtin.calling_convention"),
   ("AddressSpace", "std.memory.address_space"), ("Ordering", "std.atomic.atomic"),
   ("PrefetchOptions", "std.sys.intrinsics"), ("SourceLocation", "std.reflection.location"),
   ("Level", "std.logger.logger"), ("TestSuite", "std.testing.suite"), ("Bench", "std.benchmark.bencher"),
   ("BenchConfig", "std.benchmark.bencher"), ("BenchId", "std.benchmark.bencher"), ("BenchMetric", "std.benchmark.bencher"),
   ("FileHandle", "std.io.file"), ("BorrowedFileDescriptor", "std.io.file_descriptor"),
   ("RawFileDescriptor", "std.io.file_descriptor"), ("FileDescriptor", "std.io.file_descriptor"), ("Pipe", "std.os.process"), ("Path", "std.pathlib.path"),
   ("NamedTemporaryFile", "std.tempfile.tempfile"), ("TemporaryDirectory", "std.tempfile.tempfile"),
   ("OwnedDLHandle", "std.ffi.__init__"), ("ComplexSIMD", "std.complex.complex")] ++
    spinLockNames.map (·, "std.utils.lock") ++ mutexNames.map (·, "std.experimental.sync.mutex")

/-- The library's name of the type `s` in the program `prog`, if it is one of `typeModules`. A struct with
parameters has a copy for their values, whose name starts with its own (`MojoGrimoire.Comptime.instanceIdent`). -/
def moduleType? (prog : Program) (s : Name) : Option Name :=
  let declared := if (prog.shown.lookup s).any (·.endsWith "]") then
    let x := (s.splitOn "__v").headD s
    if s.startsWith "`" && x != s then x ++ "`" else x
  else s
  (prog.shown.lookup (heldStruct declared) <|> genericOf? s).filter fun x => (typeModules.lookup x).isSome

/-- The module that declares the struct `s`, which writes itself as `name`, in the program `prog`. An instance `g__v…` of
one of `typeModules` that the program has from the library is of its module; a struct of the program with that name
has another one here. -/
def homeOf (prog : Program) (s : Name) (name : String) : String :=
  let g := (name.splitOn "[").headD ""
  (guard (s.startsWith (g ++ "__v") && prog.shown.lookup g == some g) *> typeModules.lookup g).getD (prog.moduleOf s)

/-- Whether `s` is such a type. -/
def hasModule (prog : Program) (s : Name) : Bool := (moduleType? prog s).isSome

/-- The name of such a type `s`, applied to `types`, `depth` types deep in that of
another, where `text` names a type. An output has two parameters that no name shows. -/
def moduleText (prog : Program) (depth : Nat) (s : Name) (types : Option (List Ty)) (text : Ty → Option String) :
    Option String := do
  let x ← moduleType? prog s
  let args ← if x == "BorrowedFileDescriptor" then some ["{}", "{}"] else (types.getD []).mapM text
  let name := ((prog.shown.lookup s).filter (·.endsWith "]")).getD x
  pure (namedInModule depth (← typeModules.lookup x) name ++ if args.isEmpty then "" else s!"[{", ".intercalate args}]")

/-- The type of the error of `popitem` of an empty dictionary, for a program that
does not import its name. -/
def emptyDictName : Name := appliedName "EmptyDictError" []

/-- The type of such errors whose values are written `text`, under the name of one of them. -/
def emptyErrorSource (text : String) : String := s!"
struct EmptyDictError(ImplicitlyCopyable, Movable, Writable):
    def __init__(out self):
        pass

    def write_to(self, mut writer: Some[Writer]):
        writer.write(\"{text}\")

    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(\"{text}\")
"

/-- The operations that raise an `IOError`: the name of the call that does the work,
its parameters, and the type of its result, if it has one. -/
def ioOperations : List (String × List (String × String) × Option String) := [
  ("fileOpen", [("path", "String"), ("mode", "String")], some "Int"),
  ("fileRead", [("file", "Int"), ("size", "Int"), ("what", "String")], some "String"),
  ("fileReadBytes", [("file", "Int"), ("size", "Int"), ("what", "String")], some "List[UInt8]"),
  ("fileWriteAll", [("file", "Int"), ("bytes", "List[UInt8]")], none),
  ("fileSeek", [("file", "Int"), ("offset", "Int"), ("whence", "UInt8")], some "UInt64"),
  ("fileRemove", [("path", "String")], none),
  ("directoryMake", [("path", "String"), ("mode", "Int")], none),
  ("directoriesMake", [("path", "String"), ("mode", "Int"), ("exists", "Bool")], none),
  ("directoryRemove", [("path", "String")], none),
  ("directoryNames", [("path", "String")], some "List[String]"),
  ("fileStatus", [("what", "String"), ("path", "String"), ("last", "Bool")], some "List[Int]"),
  ("linkMake", [("target", "String"), ("path", "String")], none),
  ("nameAdd", [("path", "String"), ("other", "String")], none),
  ("directoryChange", [("path", "String")], none),
  ("descriptorCopy", [("file", "Int")], some "Int"),
  ("descriptorClose", [("file", "Int")], none),
  ("descriptorEnter", [("file", "Int")], none)]

/-- The two functions around the call `_f` of `ioOperations`: one that raises its
error as an `Error`, and `_fTyped`, which raises it as an `IOError`. -/
def ioOperation (f : String) (params : List (String × String)) (result : Option String) : String :=
  let ps := ", ".intercalate (params.map fun (x, t) => s!"{x}: {t}")
  let call := s!"({", ".intercalate (params.map (·.1))})"
  let to := result.elim "" (" -> " ++ ·)
  let gives := if result.isSome then "return " else ""
  s!"
def _{f}Plain({ps}) raises{to}:
    {gives}_{f}{call}

def _{f}Typed({ps}) raises IOError{to}:
    try:
        {gives}_{f}Plain{call}
    except e:
        raise _ioError(e)
"

/-- The operations of `ioOperations` that the texts `sources` use. -/
def ioOperationsIn (sources : String) : String :=
  String.join ((ioOperations.filter fun (f, _) => sources.contains s!"_{f}Typed(").map fun (f, ps, r) => ioOperation f ps r)

end MojoGrimoire.Parse
