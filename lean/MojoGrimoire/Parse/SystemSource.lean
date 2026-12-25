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
    return _pathIsFile(path.path) or _pathIsDirectory(path.path)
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
struct BorrowedFileDescriptor(ImplicitlyCopyable, Movable):
    var _file: Int

    def __init__(out self, file: Int):
        self._file = file

    def write(mut self, text: String):
        _fileWrite(self._file, text)

    def write_string(mut self, string: String):
        _fileWrite(self._file, string)

    def _print(self, text: String):
        _fileWrite(self._file, text)
"

/-- The standard output and error output of `std.sys`. -/
def descriptorSources : List (Name × String) := [
  ("stdout", "
def _stdout() -> BorrowedFileDescriptor:
    return BorrowedFileDescriptor(1)
"),
  ("stderr", "
def _stderr() -> BorrowedFileDescriptor:
    return BorrowedFileDescriptor(2)
")]

/-- The call `join(a, b, …)` of `std.os.path` as calls that join two paths each. -/
def bindJoin (e : Expr) : Expr :=
  match e with
  | .call "join" (a :: b :: rest) => (b :: rest).foldl (fun path x => .call "$joinTwo" [path, x]) (.call "join" [a])
  | e => e

/-- The call `p.joinpath(a, b, …)` as calls that join one text each, or as a
copy of the path when there is none. -/
def bindJoinPath (e : Expr) : Expr :=
  match e with
  | .method p "joinpath" [] => .method p "$joinpath" []
  | .method p "joinpath" (a :: b :: rest) =>
    (b :: rest).foldl (fun path x => .method (.deref "$refOutput" path) "joinpath" [x]) (.method p "joinpath" [a])
  | e => e

mutual
/-- Whether the statement declares a variable `x`, in a block of its own too. -/
def stmtDeclares (x : Name) : Stmt → Bool
  | .decl y .. | .refDecl y _ => x == y
  | .ifElse _ a b => blockDeclares x a || blockDeclares x b
  | .whileLoop _ b => blockDeclares x b
  | _ => false

/-- Whether one of the statements declares a variable `x` (`stmtDeclares`). -/
def blockDeclares (x : Name) : List Stmt → Bool
  | [] => false
  | s :: rest => stmtDeclares x s || blockDeclares x rest
end

/-- The expression `e` with a new value in place of one of `outputs`, which are
the names of `descriptorSources` that a function reads and does not declare. -/
def bindOutput (outputs : List Name) (e : Expr) : Expr :=
  match e with
  | .place (.var x) => if outputs.contains x then .call ("$" ++ x) [] else e
  | .method (.var x) m args =>
    if outputs.contains x then .method (.deref "$refOutput" (.call ("$" ++ x) [])) m args else e
  | e => e

end MojoGrimoire.Parse
