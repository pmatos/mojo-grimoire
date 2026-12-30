import MojoGrimoire.Core.Held
import MojoGrimoire.Core.Library
import MojoGrimoire.Parse.Lexer

/-!
The library's types for the number of an open file (#2509): `RawFileDescriptor`, which is only a
number, `FileDescriptor`, which owns one, `BorrowedFileDescriptor`, which is a view of an owner,
and `Pipe`, which owns two. They are texts in the language itself, which a program that names one of
them, or an output, has after its own declarations. The rules are in `tests/sweep/file-descriptors/README.md`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The number of an open file, which owns nothing. A write that fails is silent. `handles` says
whether the program has the type of a file. -/
def rawSource (handles : Bool) : String := "
struct RawFileDescriptor(TrivialRegisterPassable, Writer):
    var _value: Int32

    def __init__(out self, value: Int32 = 1):
        if value < 0:
            _descriptorRefused()
        self._value = value

    def __init__(out self, *, unsafe_unchecked_value: Int32):
        self._value = unsafe_unchecked_value
" ++ (if handles then "
    def __init__(out self, f: FileHandle):
        self._value = Int32(f._file)
" else "") ++ "
    def _raw(self) -> Int32:
        return self._value

    def _number(self) -> Int:
        return Int(self._value)

    def isatty(self) -> Bool:
        return _fileIsTerminal(self._number())

    def write_string(mut self, string: StringSpan[_]):
        _fileWrite(self._number(), String(string))

    def write_bytes(mut self, bytes: Span[UInt8, _]):
        _fileSend(self._number(), List(bytes))

    def read_bytes(mut self, buffer: MutSpan[UInt8, _]) raises IOError -> Int:
        var found = _fileReadBytesTyped(self._number(), len(buffer), \"read\")
        for i in range(len(found)):
            buffer[i] = found[i]
        return len(found)

    def close(self) raises IOError:
        _descriptorCloseTyped(self._number())

    def fchdir(self) raises IOError:
        _descriptorEnterTyped(self._number())
"

/-- A view of an owner or of a file, which it keeps alive. -/
def borrowedSource (owners handles : Bool) : String :=
  let view (name type value : String) := s!"
    @implicit
    def __init__(out self, ref[Self.origin] {name}: {type}):
        self._value = {value}
"
  "
struct BorrowedFileDescriptor[origin: ImmOrigin](TrivialRegisterPassable, Writer):
    var _value: RawFileDescriptor
" ++ (if owners then view "fd" "FileDescriptor" "fd._value" else "") ++
  (if handles then view "f" "FileHandle" "RawFileDescriptor(unsafe_unchecked_value=Int32(f._file))" else "") ++ "
    def __init__(out self, *, unsafe_from_raw: RawFileDescriptor):
        self._value = unsafe_from_raw

    def _raw(self) -> Int32:
        return self._value._value

    def _number(self) -> Int:
        return Int(self._value._value)

    def isatty(self) -> Bool:
        return self._value.isatty()

    def write_string(mut self, string: StringSpan[_]):
        self._value.write_string(string)

    def write_bytes(mut self, bytes: Span[UInt8, _]):
        self._value.write_bytes(bytes)
"

/-- The name of the type of what `print` writes to, which no program can write. -/
def outputName : Name := appliedName "Output" []

/-- What `print` writes to: a view, which has no text of its own among the values of the call, and
whether the call has `flush=True`. It is made of a view or of what a view is made of. `_outputOf` takes
what is neither, which is an error. `_printed` is what a `print` that names nothing writes to: the number 1. -/
def outputSource (owners handles : Bool) : String :=
  let view (name type value : String) := s!"
    def __init__(out self, ref[Self.origin] {name}: {type}, flush: Bool):
        self._to = {value}
        self._flush = flush
"
  "
struct _Output[origin: ImmOrigin](TrivialRegisterPassable, Writable):
    var _to: Int
    var _flush: Bool

    def __init__(out self, view: BorrowedFileDescriptor[Self.origin], flush: Bool):
        self._to = view._number()
        self._flush = flush
" ++ (if owners then view "fd" "FileDescriptor" "fd._number()" else "") ++
  (if handles then view "f" "FileHandle" "f._file" else "") ++ "
    def write_to(self, mut writer: Some[Writer]):
        pass

def _outputOf(file: BorrowedFileDescriptor[_], flush: Bool) -> Bool:
    return flush

def _printed(flush: Bool) -> _Output[ImmStaticOrigin]:
    return _Output(BorrowedFileDescriptor[ImmStaticOrigin](unsafe_from_raw=RawFileDescriptor(1)), flush)
"

/-- The owner of the number of an open file, which the program must end. -/
def ownedSource : String := "
struct FileDescriptor(Movable, not Deinitable):
    var _value: RawFileDescriptor

    def __init__(out self, *, unsafe_raw_fd: RawFileDescriptor):
        self._value = unsafe_raw_fd

    def __init__(out self, *, copy_borrowed: BorrowedFileDescriptor[_]) raises IOError:
        var number = _descriptorCopyTyped(copy_borrowed._number())
        self._value = RawFileDescriptor(unsafe_unchecked_value=Int32(number))

    def _raw(self) -> Int32:
        return self._value._value

    def _number(self) -> Int:
        return Int(self._value._value)

    def close(deinit self) raises IOError:
        self._value.close()

    def unsafe_into_raw(deinit self) -> RawFileDescriptor:
        return self._value
"

/-- Two numbers that a pipe joins, the first one to read from, and the second to write to. -/
def pipeSource : String := "
struct Pipe(Movable):
    var fd_in: Optional[RawFileDescriptor]
    var fd_out: Optional[RawFileDescriptor]

    def __init__(out self, in_close_on_exec: Bool = True, out_close_on_exec: Bool = True) raises:
        var numbers = _pipeMake(in_close_on_exec, out_close_on_exec)
        self.fd_in = RawFileDescriptor(unsafe_unchecked_value=Int32(numbers[0]))
        self.fd_out = RawFileDescriptor(unsafe_unchecked_value=Int32(numbers[1]))

    def __deinit__(deinit self):
        if self.fd_out:
            _fileClose(self.fd_out.value()._number())
        if self.fd_in:
            _fileClose(self.fd_in.value()._number())

    def set_input_only(mut self):
        if self.fd_out:
            _fileClose(self.fd_out.value()._number())
        self.fd_out = None

    def set_output_only(mut self):
        if self.fd_in:
            _fileClose(self.fd_in.value()._number())
        self.fd_in = None

    def write_bytes(mut self, bytes: Span[UInt8, _]) raises:
        if not self.fd_out:
            raise Error(\"Can not write from read only side of pipe\")
        self.fd_out.value().write_bytes(bytes)

    def read_bytes(mut self, buffer: MutSpan[UInt8, _]) raises -> Int:
        if not self.fd_in:
            raise Error(\"Can not read from write only side of pipe\")
        return self.fd_in.value().read_bytes(buffer)
"

/-- What an optional value holds that is made of a number: nothing for -1, which stands for none. -/
def nicheSource : String := "
def _heldDescriptors(file: RawFileDescriptor) -> List[RawFileDescriptor]:
    if file._value == -1:
        return List[RawFileDescriptor]()
    return [file]
"

/-- The standard output, error output and input of `std.sys`. -/
def descriptorSources : List (Name × String) :=
  [("stdout", 1), ("stderr", 2), ("stdin", 0)].map fun (x, (n : Nat)) => (x, s!"
def _{x}() -> BorrowedFileDescriptor[ImmStaticOrigin]:
    return BorrowedFileDescriptor[ImmStaticOrigin](unsafe_from_raw=RawFileDescriptor({n}))
")

/-- The type of `stdout`, `stderr` and `stdin`: a view of an open file that nothing owns. -/
def outputTy : Ty := .struct (heldName "BorrowedFileDescriptor" [(.reading, .static)])

/-- What inference puts calls of in a program that has it: the functions of these texts, before the type `outputName`. -/
def inferredCalls : List Name := ["$outputOf", "$printed", "$heldDescriptors"]

/-- The names of these texts that start with `_` and that a program can write. -/
def descriptorMembers : List Name := ["_value", "_raw", "_get_raw_fd", "_fd", "_file_handle"]

/-- Whether `print` or another call among the tokens `ks` has an argument `x=`. -/
def givesKeyword (ks : List Tok) (x : Name) : Bool := (ks.zip (ks.drop 1)).any (· == (.ident x, .sym "="))

/-- The texts of these types that a program with the tokens `ks` needs. `asked` says whether it uses a name of the
library, `handles` whether it has the type of a file, `outputs` which of `descriptorSources` it imports, and
`logs` whether something else needs the type of an output. -/
def descriptorTexts (ks : List Tok) (asked : Name → Bool) (handles : Bool) (outputs : List Name) (logs : Bool) :
    List String :=
  let has (x : Name) := ks.contains (.ident x)
  let own := has "_file_handle" || asked "RawFileDescriptor" || asked "BorrowedFileDescriptor" || asked "FileDescriptor" || asked "Pipe"
  let prints := givesKeyword ks "file"
  let flushes := has "flush" && (own || has "external_call" || has "_get_raw_fd")
  if !(own || prints || logs || flushes || !outputs.isEmpty || handles && (has "_get_raw_fd" || has "_fd")) then [] else
  let owners := asked "FileDescriptor" || has "_fd"
  -- Only these can give a number below 0.
  let niche := has "Optional" && (has "unsafe_unchecked_value" || has "_value")
  [rawSource handles, borrowedSource owners handles] ++ (if owners then [ownedSource] else []) ++
    (if prints || logs || flushes then [outputSource owners handles] else []) ++
    (if niche then [nicheSource] else []) ++ (if asked "Pipe" then [pipeSource] else []) ++ outputs.filterMap (descriptorSources.lookup ·)

end MojoGrimoire.Parse
