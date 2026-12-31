import MojoGrimoire.Parse.OriginMembers
import MojoGrimoire.Check.InputCalls
import MojoGrimoire.Parse.ErrorSource
import MojoGrimoire.Parse.ForeignSource
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.Library
import MojoGrimoire.Parse.OutputNames
import MojoGrimoire.Parse.SystemSource
import MojoGrimoire.Parse.TemporarySource

/-!
The library's types and functions that read what surrounds a run (#1821), in
the language itself: `open` and the `FileHandle` that it gives, `Path`,
`input` and `argv`.

They are declared after a program that uses one of them. A name that the
program declares itself, or does not import, stays its own, and the texts
then use a name that no program can write.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The members of `Path`, of `FileHandle` and of what `stat` gives that the model lacks:
they need the disk or the number of an open file. -/
def unmodelledFileMember (s m : Name) : Bool :=
  match s with
  | "Path" | "Path[]" =>
    false
  | "stat_result" | "stat_result[]" =>
    ["st_dev", "st_ino", "st_blocks", "st_blksize"].contains m
  | "FileHandle" | "FileHandle[]" | "NamedTemporaryFile" | "NamedTemporaryFile[]" => m == "_get_raw_fd"
  | _ => false

/-- An open file, which closes when it dies. -/
def handleSource : String := "
struct FileHandle(Movable, Writer):
    var _file: Int

    def __init__(out self, path: String, mode: String) raises IOError:
        self._file = _fileOpenTyped(path, mode)

    def __deinit__(deinit self):
        _fileClose(self._file)

    def __enter__(var self) -> Self:
        return self^

    def close(deinit self) raises IOError:
        _fileClose(self._file)

    def read(self, size: Int = -1) raises IOError -> String:
        return _fileReadTyped(self._file, size, \"read\")

    def read_bytes(self, size: Int = -1) raises IOError -> List[UInt8]:
        return _fileReadBytesTyped(self._file, size, \"read\")

    def seek(self, offset: Int, whence: UInt8 = 0) raises IOError -> UInt64:
        return _fileSeekTyped(self._file, offset, whence)

    def write(mut self, text: String):
        _fileWrite(self._file, text)

    def write_string(mut self, string: StringSpan[_]):
        _fileWriteString(self._file, String(string))

    def _print(self, text: String):
        _fileWrite(self._file, text)

    def _readFor(self, path: String) raises IOError -> String:
        return _fileReadTyped(self._file, -1, \"read \" + path)

    def _readBytesFor(self, path: String) raises IOError -> List[UInt8]:
        return _fileReadBytesTyped(self._file, -1, \"read \" + path)
"

/-- The method of an open file that fills a buffer with bytes, as many as there are. -/
def handleBufferSource : String := "
    def read[dt: DType](self, buffer: MutSpan[Scalar[dt], _]) raises IOError -> Int:
        var first = buffer.unsafe_ptr()
        var size = Int(first + 1) - Int(first)
        var found = _fileReadBytesTyped(self._file, len(buffer) * size, \"read\")
        var bytes = first.unsafe_bitcast[UInt8]()
        for i in range(len(found)):
            bytes[i] = found[i]
        return len(found)
"

/-- The methods of an open file that write bytes. One that is not open for writing
stops `write_bytes`, and is an error of `write_all`. -/
def handleBytesSource : String := descriptorBytesSource ++ "
    def write_all(mut self, bytes: Span[UInt8, _]) raises IOError:
        _fileWriteAllTyped(self._file, List(bytes))
"

/-- The method of a path that writes bytes. -/
def pathBytesSource : String := "
    def write_bytes(self, bytes: Span[UInt8, _]) raises IOError:
        var file = self._open(\"w\")
        file.write_bytes(bytes)
"

/-- A path, which is its text. -/
def pathSource : String := "
struct Path(ImplicitlyCopyable, Movable, Writable, Comparable, Hashable, Boolable):
    var path: String

    def __init__(out self) raises:
        self.path = _workingDirectory()

    @implicit
    def __init__(out self, path: StringSpan[_]):
        self.path = String(path)

    @implicit
    def __init__(out self, path: String):
        self.path = path

    def __eq__(self, other: Path) -> Bool:
        return self.path == other.path

    def __ne__(self, other: Path) -> Bool:
        return self.path != other.path

    def __lt__(self, rhs: Path) -> Bool:
        return self.path < rhs.path

    def __le__(self, rhs: Path) -> Bool:
        return self.path <= rhs.path

    def __gt__(self, rhs: Path) -> Bool:
        return self.path > rhs.path

    def __ge__(self, rhs: Path) -> Bool:
        return self.path >= rhs.path

    def __bool__(self) -> Bool:
        return self.path != \"\"

    def __fspath__(self) -> String:
        return self.path

    def __truediv__(self, suffix: Path) -> Path:
        return self.joinpath(suffix.path)

    def __truediv__(self, suffix: StringSpan[_]) -> Path:
        return self.joinpath(String(suffix))

    def __itruediv__(mut self, suffix: String):
        self = self.joinpath(suffix)

    def _joinpath(self) -> Path:
        return self

    def _joinEach(self, *pathsegments: String) -> Path:
        return self

    def joinpath(self, suffix: String) -> Path:
        if self.path.endswith(\"/\"):
            return Path(self.path + suffix)
        return Path(self.path + \"/\" + suffix)

    def expanduser(self) raises -> Path:
        return Path(_pathUser(self.path))

    @staticmethod
    def home() raises -> Path:
        return Path(_pathUser(\"~\"))

    @staticmethod
    def devnull() -> Path:
        return Path(\"/dev/null\")

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self.path)

    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(_pathRepr(self.path))

    def name(self) -> String:
        return _pathName(self.path)

    def suffix(self) -> String:
        return _pathSuffix(self.path)

    def exists(self) -> Bool:
        return _pathIsThere(self.path)

    def is_file(self) -> Bool:
        return _pathIsFile(self.path)

    def is_dir(self) -> Bool:
        return _pathIsDirectory(self.path)

    def listdir(self) raises IOError -> List[Path]:
        var found = List[Path]()
        for x in _directoryNamesTyped(self.path):
            found.append(Path(x))
        return found^

    def _open(self, mode: String) raises IOError -> FileHandle:
        return FileHandle(self.path, mode)

    def read_text(self) raises IOError -> String:
        return self._open(\"r\")._readFor(self.path)

    def read_bytes(self) raises IOError -> List[UInt8]:
        return self._open(\"r\")._readBytesFor(self.path)

    def write_text(self, value: String) raises IOError:
        self._open(\"w\")._print(value)

    def __hash__(self, mut hasher: Some[Hasher]):
        hasher._update(self.path)
"

/-- The error with which an iterator says that it has nothing left (#2047). -/
def stopSource : String := "
struct StopIteration(TrivialRegisterPassable, Writable):
    def __init__(out self):
        pass

    def write_to(self, mut writer: Some[Writer]):
        writer.write(\"StopIteration\")

    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(\"StopIteration()\")
"

/-- What opens a file. -/
def openSource : String := "
def open(path: Path, mode: String) raises IOError -> FileHandle:
    return FileHandle(path.path, mode)
"

/-- What reads a line of standard input. -/
def inputSource : String := "
def input(prompt: String = \"\") raises -> String:
    return _inputLine(prompt)
"

/-- The view of the arguments of the program, which nothing can change. -/
def argumentsSource : String := "
def _argumentsView(names: List[String]) -> ImmSpan[String, origin_of(names[0])]:
    return names[:]
"

/-- Whether the tokens `toks` call a function by the name `f`, which is
neither a member nor one that is declared there. -/
def callsName (toks : List Token) (f : Name) : Bool :=
  let ks := toks.map (·.tok)
  ((Tok.newline :: ks).zip (ks.zip (ks.drop 1))).any fun (before, k, after) =>
    k == .ident f && after == .sym "(" && before != .sym "." && before != .ident "def"

/-- The tokens `ks` without the names that lines import. `inside` says that the first stands in such a line. -/
def withoutImports (inside : Bool) : List Tok → List Tok
  | [] => []
  | .newline :: ks => .newline :: withoutImports false ks
  | k :: ks => if inside then withoutImports true ks else k :: withoutImports (k == .ident "import") ks

/-- Whether the tokens `toks` have the name `f` where nothing calls it, and which is neither a member nor
one that is declared or imported there. Without `bracketed`, a name with brackets after it does not count. -/
def namesUncalled (toks : List Token) (f : Name) (bracketed : Bool := true) : Bool :=
  let ks := withoutImports false (toks.map (·.tok))
  ((Tok.newline :: ks).zip (ks.zip (ks.drop 1))).any fun (before, k, after) =>
    k == .ident f && after != .sym "(" && (bracketed || after != .sym "[") && !["def", "var", "ref"].any (before == .ident ·) && before != .sym "."

/-- The program `prog` with the declarations of `lib` after its own. -/
def withDeclarations (prog lib : Program) : Program :=
  { prog with
    structs := prog.structs ++ lib.structs
    funs := prog.funs ++ lib.funs
    order := prog.order ++ lib.order.map fun
      | .struct k ms => .struct (k + prog.structs.length) ms
      | .func k => .func (k + prog.funs.length)
    generics := prog.generics ++ lib.generics
    defaults := prog.defaults ++ lib.defaults
    markers := prog.markers ++ lib.markers
    signatures := prog.signatures ++ lib.signatures
    cases := prog.cases ++ lib.cases
    -- The kinds of errors write themselves with the name of their type.
    shown := prog.shown ++ (lib.structs.map (·.name)).filterMap fun x =>
      if (typeModules.lookup x).isSome then some (x, x) else (hiddenFile? x).map (x, ·) }

/-- The variable that holds the arguments of the program in a function that
asks for them. -/
def argumentsVar : Name := "$arguments"

/-- What `e.get_stack_trace()` gives for an error `e`: nothing, since a run
records where an error was raised only when a variable of its environment asks. -/
def stackTraceSource : String := "
def _stackTrace(e: Error) -> Optional[String]:
    return None
"

/-- The names of `std.os` for what `seek` counts from, and their values. -/
def whenceNames : List (Name × Int) := [("SEEK_SET", 0), ("SEEK_CUR", 1), ("SEEK_END", 2)]

/-- The value of the name that `e` is, if it is one of `names` for what `seek`
counts from. -/
def bindWhence (names : List Name) (e : Expr) : Expr :=
  match e with
  | .place (.var x) => if !names.contains x then e else
      ((whenceNames.lookup x).map fun n => .call "UInt8" [.int n]).getD e
  | e => e

/-- The function `fd` with each call `argv()` as a view of the arguments,
which a variable of the function's own holds. -/
def bindArguments (fd : FunDecl) : FunDecl :=
  let view : Expr → Expr
    | .call "argv" [] => .call "$argumentsView" [.place (.var argumentsVar)]
    | .call "argv" args => .call (Check.systemCallee "argv") args
    | e => e
  let body := Stmt.blockMapIn id view fd.body
  if body == fd.body then fd else
  { fd with body := .decl argumentsVar (.list .string) (some (.call argumentsVar [])) :: body }

/-- The program `prog` with `f` applied to the values of its constants. -/
def mapConstants (prog : Program) (f : Expr → Expr) : Program :=
  { prog with constants := prog.constants.map fun c => { c with value := c.value.map (Expr.mapIn id f) } }

/-- The declarations of the library that the program `prog`, with the tokens
`toks`, uses to read what surrounds it, and whether it uses its arguments. -/
def inputLibrary (toks : List Token) (prog : Program) : Program × Bool :=
  let imports := importsOf toks
  let taken (x : Name) := prog.structs.any (·.name == x) || prog.funs.any (·.name == x) ||
    prog.constants.any (·.name == x)
  -- What `stat` gives, for the files that name the function, the method or the type.
  let status := toks.any fun t => [.ident "stat", .ident "lstat", .ident "stat_result"].contains t.tok
  -- What writes bytes, for the files that name one of these methods.
  let bytes := toks.any fun t => [.ident "write_bytes", .ident "write_all"].contains t.tok
  let ks := toks.map (·.tok)
  let fills := (ks.zip ((ks.drop 1).zip (ks.drop 2))).any fun (m, bracket, arg) =>
    m == .ident "read" && bracket == .sym "(" && arg != .sym ")"
  let opens := callsName toks "open" && !taken "open"
  let path := imports.contains "Path" && !taken "Path"
  let handle := toks.any (·.tok == .ident "FileHandle") && !taken "FileHandle"
  let arguments := imports.contains "argv" && !taken "argv"
  let asked := fun (xs : List (Name × String)) => xs.filter fun (x, _) => imports.contains x && !taken x
  let system := asked (osSources ++ osPathSources ++ linkSources)
  let temporary := asked temporarySources
  let outputs := asked descriptorSources
  -- A `Logger` holds where it writes (`loggerSource`).
  let logs := imports.contains "Logger" && !taken "Logger"
  let errors := asked errorSources
  let error := (imports.contains "ErrNo" || !errors.isEmpty) && !taken "ErrNo"
  let named (x : Name) (own : Bool) : Name × Ty := (x, .struct (if own then x else appliedName x []))
  let σ := [named "Path" path, named "FileHandle" (!taken "FileHandle"), named "BorrowedFileDescriptor" false,
    named "_CTimeSpec" false, named "stat_result" (imports.contains "stat_result" && !taken "stat_result"),
    named "ErrNo" (imports.contains "ErrNo" && error), named "IOError" (imports.contains "IOError" && !taken "IOError"),
    named "IOErrorKind" (imports.contains "IOErrorKind" && !taken "IOErrorKind")]
  let stops := (boundsIterable toks ||
    toks.any fun t => [.ident stopName, .ident "Iterator", .ident "next", .ident "__next__"].contains t.tok) && !taken stopName
  let files := opens || path || handle || !system.isEmpty
  -- The trait of paths is declared where the program or the text of an open library names it (`buildLibrary`).
  let likePath := if ["PathLike", "OwnedDLHandle", openedFunction].any imports.contains then
    pathSource.replace "Boolable):" s!"Boolable, {if imports.contains "PathLike" then "PathLike" else Name.ofLibrary "PathLike"}):" else pathSource
  let sources := (if stops then [stopSource] else []) ++
    (if imports.contains "EmptyDictError" && !taken "EmptyDictError" then [emptyErrorSource "EmptyDictError()"] else []) ++
    (if files then
      [handleSource ++ (if bytes then handleBytesSource else "") ++ (if fills then handleBufferSource else "")] ++ (if status then [statusSource] else []) ++
        [likePath ++ (if status then pathStatusSource else "") ++ (if bytes then pathBytesSource else "")] else []) ++ (if opens then [withTextForm openSource] else []) ++
    (if (callsName toks "input" || namesUncalled toks "input") && !taken "input" then [inputSource] else []) ++
    (if toks.any (·.tok == .ident "get_stack_trace") then [stackTraceSource] else []) ++
    (if arguments then [argumentsSource] else []) ++ system.map (withTextForm ·.2) ++ (asked kindSources).map (·.2) ++
    (if temporary.isEmpty then [] else temporaryDirectorySource :: temporary.map (·.2)) ++
    (if outputs.isEmpty && !logs then [] else [descriptorSource ++ (if bytes then descriptorBytesSource else "")]) ++ outputs.map (·.2) ++
    (if error then [errorSource] else []) ++ errors.map (·.2)
  -- An operation on files raises an `IOError` (#1918).
  let sources := String.join sources
  let sources := if files || imports.contains "IOError" || imports.contains "IOErrorKind" then
    ioErrorSource ++ ioOperationsIn sources ++ sources else sources
  (((libraryText σ sources).getD { structs := [], funs := [] }), arguments)

/-- The program `prog`, as parsed from the tokens `toks`, with the
declarations of the library that it uses to read what surrounds it, and its
functions `bodies`, each with the lines of its statements. -/
def withInput (toks : List Token) (prog : Program) (bodies : List (Declared × List Nat)) :
    Program × List (Declared × List Nat) :=
  let (lib, arguments) := inputLibrary toks prog
  let whence := (importsOf toks).filter fun x => whenceNames.any (·.1 == x)
  let joins := lib.funs.any (·.name == "join")
  let paths := lib.structs.any (·.methods.any (·.name == "joinpath")) &&
    !prog.structs.any (·.methods.any (·.name == "joinpath"))
  let status := lib.structs.any (·.fields.any (·.1 == "st_mode")) &&
    !prog.structs.any (·.fields.any (statusFields.contains ·.1))
  let outputs := (descriptorSources.map (·.1)).filter fun x => lib.funs.any (·.name == "$" ++ x)
  let errors := lib.structs.any (·.name == "ErrNo")
  let (prog, bodies) := if whence.isEmpty && !joins && !paths && !status && outputs.isEmpty && !errors then (prog, bodies) else
    let bind (e : Expr) :=
      let e := if joins then bindJoin e else e
      let e := if status then bindStatus e else e
      let e := if errors then bindError e else e
      bindWhence whence (if paths then bindJoinPath e else e)
    let f (fd : FunDecl) :=
      let outputs := outputs.filter fun x => !fd.params.any (·.name == x)
      let fd := FunDecl.mapIn id bind fd
      { fd with body := bindOutputs outputs fd.body }
    (mapConstants (mapFuns prog f) (bindOutput outputs ∘ bind), bodies.map fun (d, lines) => ({ d with decl := f d.decl }, lines))
  if lib.structs.isEmpty && lib.funs.isEmpty then (prog, bodies) else
  let prog := withDeclarations prog lib
  if !arguments then (prog, bodies) else
  let list : Expr → Expr
    | .call "argv" [] => .call argumentsVar []
    | e => e
  (mapConstants (mapFuns prog bindArguments) list, bodies.map fun (d, lines) =>
    let decl := bindArguments d.decl
    ({ d with decl }, if decl.body.length > d.decl.body.length then lines.headD d.line :: lines else lines))

end MojoGrimoire.Parse
