import MojoGrimoire.Parse.Generics
import MojoGrimoire.Core.Syntax

/-!
The library's functions that change files and directories or take paths
apart, and the standard output and error output (#1821), in the language
itself (`MojoGrimoire.Parse.withInput`). Each is declared only after a
program that imports it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The functions of `std.os` on files and directories. The rights that `mode`
gives to a directory show only in what `stat` says of it. -/
def osSources : List (Name × String) := [
  ("remove", "
def remove(path: Path) raises IOError:
    _fileRemoveTyped(path.path)
"),
  ("unlink", "
def unlink(path: Path) raises IOError:
    _fileRemoveTyped(path.path)
"),
  ("mkdir", "
def mkdir(path: Path, mode: Int = 511) raises IOError:
    _directoryMakeTyped(path.path, mode)
"),
  ("makedirs", "
def makedirs(path: Path, mode: Int = 511, exist_ok: Bool = False) raises IOError:
    _directoriesMakeTyped(path.path, mode, exist_ok)
"),
  ("rmdir", "
def rmdir(path: Path) raises IOError:
    _directoryRemoveTyped(path.path)
"),
  ("removedirs", "
def removedirs(path: Path) raises IOError:
    _directoryRemoveTyped(path.path)
    _parentsRemove(path.path)
"),
  ("listdir", "
def listdir(path: Path) raises IOError -> List[String]:
    return _directoryNamesTyped(path.path)
")]

/-- The functions of `std.os.path`. -/
def osPathSources : List (Name × String) := [
  ("exists", "
def exists(path: Path) -> Bool:
    return _pathIsThere(path.path)
"),
  ("isfile", "
def isfile(path: Path) -> Bool:
    return _pathIsFile(path.path)
"),
  ("isdir", "
def isdir(path: Path) -> Bool:
    return _pathIsDirectory(path.path)
"),
  ("getsize", "
def getsize(path: Path) raises -> Int:
    return _fileSize(path.path)
"),
  ("basename", "
def basename(path: Path) -> String:
    return _pathName(path.path)
"),
  ("dirname", "
def dirname(path: Path) -> String:
    return _pathHead(path.path)
"),
  ("split", "
def split(path: Path) -> Tuple[String, String]:
    return (_pathHead(path.path), _pathName(path.path))
"),
  ("join", "
def join(path: String) -> String:
    return path

def _joinTwo(path: String, other: String) -> String:
    return _pathJoin(path, other)
"),
  ("normpath", "
def normpath(path: Path) -> String:
    return _pathNormal(path.path)
"),
  ("splitroot", "
def splitroot(path: Path) -> Tuple[String, String, String]:
    return (\"\", _pathRoot(path.path), _pathRest(path.path))
"),
  ("split_extension", "
def split_extension(path: Path) raises -> Tuple[String, String]:
    return (_pathStem(path.path), _pathExtension(path.path))
"),
  ("is_absolute", "
def is_absolute(path: Path) -> Bool:
    return path.path.startswith(\"/\")
"),
  ("expandvars", "
def expandvars(path: Path) -> String:
    return _pathVariables(path.path)
"),
  ("expanduser", "
def expanduser(path: Path) raises -> String:
    return _pathUser(path.path)
")]

/-- The name of the form of the library's function `f` that takes texts in place
of paths. -/
def textForm (f : Name) : Name := "$text_" ++ f

/-- The text `source` of a function on paths, followed by its form that takes
texts (`textForm`). A text is an argument of the function itself: what holds it
lives until the call ends, as it would not if a path were made of it first. -/
def withTextForm (source : String) : String :=
  if !source.contains ": Path" then source else
  source ++ ((source.replace ": Path" ": String").replace ".path" "").replace "def " "def _text_"

/-- The type of `stdout` and `stderr`. -/
def descriptorSource : String := "
struct BorrowedFileDescriptor(ImplicitlyCopyable, Movable, Writer):
    var _file: Int

    def __init__(out self, file: Int):
        self._file = file

    def write(mut self, text: String):
        _fileWrite(self._file, text)

    def write_string(mut self, string: StringSpan[_]):
        _fileWriteString(self._file, String(string))

    def _print(self, text: String):
        _fileWrite(self._file, text)
"

/-- The method that writes bytes to an open file. -/
def descriptorBytesSource : String := "
    def write_bytes(mut self, bytes: Span[UInt8, _]):
        _fileWriteBytes(self._file, List(bytes))
"

/-- The standard output, error output and input of `std.sys`. -/
def descriptorSources : List (Name × String) := [
  ("stdout", "
def _stdout() -> BorrowedFileDescriptor:
    return BorrowedFileDescriptor(1)
"),
  ("stderr", "
def _stderr() -> BorrowedFileDescriptor:
    return BorrowedFileDescriptor(2)
"),
  ("stdin", "
def _stdin() -> BorrowedFileDescriptor:
    return BorrowedFileDescriptor(0)
")]

/-- The call `join(a, b, …)` of `std.os.path` as calls that join two paths each. -/
def bindJoin (e : Expr) : Expr :=
  match e with
  | .call "join" (a :: b :: rest) => (b :: rest).foldl (fun path x => .call "$joinTwo" [path, x]) (.call "join" [a])
  | e => e

/-- The call `p.joinpath(a, b, …)` as calls that join one text each, or as a
copy of the path when there is none. `Path.joinpath(p, a, b, …)` is the same call,
and `Path.parts(p)` is that of `p`, which a text converts to. -/
def bindJoinPath (e : Expr) : Expr :=
  match e with
  | .method (.var "Path") "parts" args =>
    .method (.deref "$refOutput" (.method (.var "Path") "$joinpath" args)) "parts" []
  | .method (.var "Path") "joinpath" (p :: a :: rest) =>
    rest.foldl (fun path x => .method (.var "Path") "joinpath" [path, x]) (.method (.var "Path") "joinpath" [p, a])
  | .method p "joinpath" [] => .method p "$joinpath" []
  | .method p "joinpath" (a :: b :: rest) =>
    (b :: rest).foldl (fun path x => .method (.deref "$refOutput" path) "joinpath" [x]) (.method p "joinpath" [a])
  | e => e

/-- The call of the output `x` itself with the arguments `args`: that of a value
which is no function. -/
def outputCall (x : Name) (args : List Expr) : Expr :=
  .callValue (.struct (appliedName "BorrowedFileDescriptor" [])) (.call ("$" ++ x) []) args

/-- The place `p` with a new value at its root in place of one of `outputs`, which
are the names of `descriptorSources` that no declaration hides. -/
def bindOutputPlace (outputs : List Name) : Place → Place
  | .var x => if outputs.contains x then .deref "$refOutput" (.call ("$" ++ x) []) else .var x
  | .field p f => .field (bindOutputPlace outputs p) f
  | .index p i => .index (bindOutputPlace outputs p) i
  | .transferred p => .transferred (bindOutputPlace outputs p)
  | p => p

/-- The expression `e` with a new value in place of one of `outputs`
(`bindOutputPlace`). Each is a constant: `x^` fails as the transfer of any other
does, and `x += e` as that to any declaration. A call `x()` is one of a value
that is no function. -/
def bindOutput (outputs : List Name) (e : Expr) : Expr :=
  match e with
  | .place (.var x) => if outputs.contains x then .call ("$" ++ x) [] else e
  | .transfer (.var x) => if outputs.contains x then .transfer (.deref "$refOutput" (.str "")) else e
  | .transfer p => .transfer (bindOutputPlace outputs p)
  | .place p => .place (bindOutputPlace outputs p)
  | .copy p => .copy (bindOutputPlace outputs p)
  | .method p m args => .method (bindOutputPlace outputs p) m args
  | .call x (.call f [] :: rest) =>
    if x.endsWith "=" && outputs.any ("$" ++ · == f) then .call x (.place (.var f) :: rest)
    else if outputs.contains x then outputCall x (.call f [] :: rest) else e
  | .call x args => if outputs.contains x then outputCall x args else e
  | e => e

mutual
/-- The statement `s` with `bindOutput` of `outputs` in its expressions. One that
assigns to such a name assigns to a declaration, which nothing can change. -/
def bindOutputsIn (outputs : List Name) : Stmt → Stmt
  | .ifElse c a b => .ifElse (Expr.mapIn id (bindOutput outputs) c) (bindOutputs outputs a) (bindOutputs outputs b)
  | .whileLoop c b => .whileLoop (Expr.mapIn id (bindOutput outputs) c) (bindOutputs outputs b)
  | .assign (.var x) e =>
    .assign (.var (if outputs.contains x then "$" ++ x else x)) (Expr.mapIn id (bindOutput outputs) e)
  -- A constant has no place that a reference could name.
  | .refDecl y (.place (.var x)) =>
    .refDecl y (if !outputs.contains x then .place (.var x) else if y.startsWith "$" then .call ("$" ++ x) [] else .str "")
  | .assign p e => .assign (bindOutputPlace outputs (Place.mapIn id (bindOutput outputs) p)) (Expr.mapIn id (bindOutput outputs) e)
  | s => Stmt.mapIn id (bindOutput outputs) s

/-- The statements of a block as `bindOutputsIn` gives them. A variable hides the
name after its declaration, up to the end of the block. -/
def bindOutputs (outputs : List Name) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    let left := match s with
      | .decl y .. | .refDecl y _ => outputs.filter (· != y)
      | _ => outputs
    bindOutputsIn outputs s :: bindOutputs left rest
end

end MojoGrimoire.Parse
