import MojoGrimoire.Check.InputCalls
import MojoGrimoire.Parse.ForeignSource
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.Library
import MojoGrimoire.Parse.SystemSource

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

/-- The members of `Path` and of `FileHandle` that the model lacks: they need
the time, the owner or the order of files, bytes as a view, or any number of
arguments. -/
def unmodelledFileMember (s m : Name) : Bool :=
  match s with
  | "Path" | "Path[]" =>
    ["stat", "lstat", "expanduser", "home", "parts", "joinpath", "write_bytes"].contains m
  | "FileHandle" | "FileHandle[]" => ["write_bytes", "write_all", "_get_raw_fd"].contains m
  | _ => false

/-- An open file, which closes when it dies. -/
def handleSource : String := "
struct FileHandle(Movable):
    var _file: Int

    def __init__(out self, path: String, mode: String) raises:
        self._file = _fileOpen(path, mode)

    def __deinit__(deinit self):
        _fileClose(self._file)

    def __enter__(var self) -> Self:
        return self^

    def close(deinit self) raises:
        _fileClose(self._file)

    def read(self, size: Int = -1) raises -> String:
        return _fileRead(self._file, size, \"read\")

    def read_bytes(self, size: Int = -1) raises -> List[UInt8]:
        return _fileReadBytes(self._file, size, \"read\")

    def seek(self, offset: Int, whence: UInt8 = 0) raises -> UInt64:
        return _fileSeek(self._file, offset, whence)

    def write(mut self, text: String):
        _fileWrite(self._file, text)

    def write_string(mut self, string: String):
        _fileWrite(self._file, string)

    def _print(self, text: String):
        _fileWrite(self._file, text)

    def _readFor(self, path: String) raises -> String:
        return _fileRead(self._file, -1, \"read \" + path)

    def _readBytesFor(self, path: String) raises -> List[UInt8]:
        return _fileReadBytes(self._file, -1, \"read \" + path)
"

/-- A path, which is its text. -/
def pathSource : String := "
struct Path(ImplicitlyCopyable, Movable, Writable, Comparable, Hashable):
    var path: String

    def __init__(out self) raises:
        self.path = _workingDirectory()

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
        if self.path.endswith(\"/\"):
            return Path(self.path + suffix.path)
        return Path(self.path + \"/\" + suffix.path)

    def __itruediv__(mut self, suffix: Path):
        self = self / suffix

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self.path)

    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(_pathRepr(self.path))

    def name(self) -> String:
        return _pathName(self.path)

    def suffix(self) -> String:
        return _pathSuffix(self.path)

    def exists(self) -> Bool:
        return _pathIsFile(self.path) or _pathIsDirectory(self.path)

    def is_file(self) -> Bool:
        return _pathIsFile(self.path)

    def is_dir(self) -> Bool:
        return _pathIsDirectory(self.path)

    def listdir(self) raises -> List[Path]:
        var found = List[Path]()
        for x in _directoryNames(self.path):
            found.append(Path(x))
        return found^

    def _open(self, mode: String) raises -> FileHandle:
        return FileHandle(self.path, mode)

    def read_text(self) raises -> String:
        return self._open(\"r\")._readFor(self.path)

    def read_bytes(self) raises -> List[UInt8]:
        return self._open(\"r\")._readBytesFor(self.path)

    def write_text(self, value: String) raises:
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
"

/-- What opens a file. -/
def openSource : String := "
def open(path: Path, mode: String) raises -> FileHandle:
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
    signatures := prog.signatures ++ lib.signatures }

/-- The variable that holds the arguments of the program in a function that
asks for them. -/
def argumentsVar : Name := "$arguments"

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
  let opens := callsName toks "open" && !taken "open"
  let path := imports.contains "Path" && !taken "Path"
  let handle := toks.any (·.tok == .ident "FileHandle") && !taken "FileHandle"
  let arguments := imports.contains "argv" && !taken "argv"
  let asked := fun (xs : List (Name × String)) => xs.filter fun (x, _) => imports.contains x && !taken x
  let system := asked (osSources ++ osPathSources)
  let outputs := asked descriptorSources
  let errors := asked errorSources
  let error := (imports.contains "ErrNo" || !errors.isEmpty) && !taken "ErrNo"
  let named (x : Name) (own : Bool) : Name × Ty := (x, .struct (if own then x else appliedName x []))
  let σ := [named "Path" path, named "FileHandle" (!taken "FileHandle"), named "BorrowedFileDescriptor" false,
    named "ErrNo" (imports.contains "ErrNo" && error)]
  let stops := toks.any (·.tok == .ident stopName) && !taken stopName
  let sources := (if stops then [stopSource] else []) ++
    (if opens || path || handle || !system.isEmpty then [handleSource, pathSource] else []) ++ (if opens then [openSource] else []) ++
    (if callsName toks "input" && !taken "input" then [inputSource] else []) ++
    (if arguments then [argumentsSource] else []) ++ system.map (·.2) ++
    (if outputs.isEmpty then [] else [descriptorSource]) ++ outputs.map (·.2) ++
    (if error then [errorSource] else []) ++ errors.map (·.2)
  (((libraryText σ (String.join sources)).getD { structs := [], funs := [] }), arguments)

/-- The program `prog`, as parsed from the tokens `toks`, with the
declarations of the library that it uses to read what surrounds it, and its
functions `bodies`, each with the lines of its statements. -/
def withInput (toks : List Token) (prog : Program) (bodies : List (Declared × List Nat)) :
    Program × List (Declared × List Nat) :=
  let (lib, arguments) := inputLibrary toks prog
  let whence := (importsOf toks).filter fun x => whenceNames.any (·.1 == x)
  let joins := lib.funs.any (·.name == "join")
  let outputs := (descriptorSources.map (·.1)).filter fun x => lib.funs.any (·.name == "$" ++ x)
  let errors := lib.structs.any (·.name == "ErrNo")
  let (prog, bodies) := if whence.isEmpty && !joins && outputs.isEmpty && !errors then (prog, bodies) else
    let bind (outputs : List Name) (e : Expr) :=
      let e := if errors then bindError e else e
      bindOutput outputs (bindWhence whence (if joins then bindJoin e else e))
    let f (fd : FunDecl) :=
      let outputs := outputs.filter fun x => !(fd.params.any (·.name == x) || blockDeclares x fd.body)
      FunDecl.mapIn id (bind outputs) fd
    (mapConstants (mapFuns prog f) (bind outputs), bodies.map fun (d, lines) => ({ d with decl := f d.decl }, lines))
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
