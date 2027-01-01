import MojoGrimoire.Core.Syntax

/-!
The library's functions on links and on the working directory, what `stat`
gives, and `std.tempfile` (#2048), in the language itself, as those of
`MojoGrimoire.Parse.osSources`.

The rule is in `tests/sweep/file-system/README.md`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What `stat` gives. The size and the number of names of a directory, which
depend on the disk, are negative here. -/
def statusSource : String := "
struct _CTimeSpec(ImplicitlyCopyable, Movable, Writable):
    var tv_sec: Int
    var tv_nsec: Int

    def __init__(out self, seconds: Int):
        self.tv_sec = seconds
        self.tv_nsec = 0

    def as_nanoseconds(self) -> Int:
        return self.tv_sec * 1000000000 + self.tv_nsec

    def write_to(self, mut writer: Some[Writer]):
        writer.write(self.as_nanoseconds(), \"ns\")

    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(\"_CTimeSpec(tv_sec=Int(\", self.tv_sec, \"), tv_nsec=Int(\", self.tv_nsec, \"))\")

struct stat_result(ImplicitlyCopyable, Movable, Writable):
    var st_mode: Int
    var st_uid: Int
    var st_gid: Int
    var st_rdev: Int
    var st_flags: Int
    var st_atimespec: _CTimeSpec
    var st_mtimespec: _CTimeSpec
    var st_ctimespec: _CTimeSpec
    var st_birthtimespec: _CTimeSpec
    var _size: Int
    var _names: Int

    def __init__(out self, found: List[Int]):
        self.st_mode = found[0]
        self.st_uid = 0
        self.st_gid = 0
        self.st_rdev = 0
        self.st_flags = 0
        self.st_atimespec = _CTimeSpec(1700000000)
        self.st_mtimespec = _CTimeSpec(1700000000)
        self.st_ctimespec = _CTimeSpec(1700000000)
        self.st_birthtimespec = _CTimeSpec(0)
        self._size = found[1]
        self._names = found[2]

    def _st_size(self) -> Int:
        if self._size < 0:
            _outside(\"the size of a directory\")
        return self._size

    def _st_nlink(self) -> Int:
        if self._names < 0:
            _outside(\"the number of names of a directory\")
        return self._names

    def write_to(self, mut writer: Some[Writer]):
        writer.write(\"os.stat_result(st_mode=\", self.st_mode, \", st_ino=?, st_dev=?, st_nlink=\", self._st_nlink())
        writer.write(\", st_uid=0, st_gid=0, st_size=\", self._st_size(), \", st_atime=\", self.st_atimespec)
        writer.write(\", st_mtime=\", self.st_mtimespec, \", st_ctime=\", self.st_ctimespec)
        writer.write(\", st_birthtime=\", self.st_birthtimespec, \", st_blocks=?, st_blksize=?, st_rdev=0, st_flags=0)\")

    def write_repr_to(self, mut writer: Some[Writer]):
        _outside(\"the `repr` of what `stat` gives\")
"

/-- The fields of what `stat` gives that are methods here, as their value can
be one that the model does not know. -/
def statusFields : List Name := ["st_size", "st_nlink"]

/-- The expression `e` with a call in place of one of `statusFields`. -/
def bindStatus (e : Expr) : Expr :=
  match e with
  | .place (.field p x) => if statusFields.contains x then .method p ("$" ++ x) [] else e
  | e => e

/-- The methods of `Path` that give what `stat` does. -/
def pathStatusSource : String := "
    def stat(self) raises IOError -> stat_result:
        return stat_result(_fileStatusTyped(\"stat\", self.path, True))

    def lstat(self) raises IOError -> stat_result:
        return stat_result(_fileStatusTyped(\"lstat\", self.path, False))
"

/-- The functions of `std.os`, `std.os.path` and `std.pathlib` on links and on
the working directory. No file is a terminal. -/
def linkSources : List (Name × String) := [
  ("stat", "
def stat(path: Path) raises IOError -> stat_result:
    return stat_result(_fileStatusTyped(\"stat\", path.path, True))
"),
  ("lstat", "
def lstat(path: Path) raises IOError -> stat_result:
    return stat_result(_fileStatusTyped(\"lstat\", path.path, False))
"),
  ("symlink", "
def symlink(target: Path, linkpath: Path) raises IOError:
    _linkMakeTyped(target.path, linkpath.path)
"),
  ("link", "
def link(oldpath: Path, newpath: Path) raises IOError:
    _nameAddTyped(oldpath.path, newpath.path)
"),
  ("chdir", "
def chdir(path: Path) raises IOError:
    _directoryChangeTyped(path.path)
"),
  ("isatty", "
def isatty(fd: Int) -> Bool:
    if fd < 0:
        return False
    if Int32(fd) < 0:
        _descriptorRefused()
    return _numberIsTerminal(fd)
"),
  ("islink", "
def islink(path: Path) -> Bool:
    return _pathIsLink(path.path)
"),
  ("lexists", "
def lexists(path: Path) -> Bool:
    return _pathIsThere(path.path) or _pathIsLink(path.path)
"),
  ("realpath", "
def realpath(path: Path) raises -> String:
    return _pathReal(path.path)
"),
  ("cwd", "
def cwd() raises -> Path:
    return Path()
")]

/-- The functions of `std.stat`, which look for the kind of a file in what
`st_mode` says. -/
def kindSources : List (Name × String) :=
  [("S_ISLNK", 0o120000), ("S_ISREG", 0o100000), ("S_ISDIR", 0o40000), ("S_ISCHR", 0o20000), ("S_ISBLK", 0o60000),
   ("S_ISFIFO", 0o10000), ("S_ISSOCK", 0o140000)].map fun (x, (kind : Nat)) =>
    (x, s!"
def {x}[T: Intable](mode: T) -> Bool:
    return Int(mode) & 61440 == {kind}
")

/-- The names of `std.tempfile`. -/
def temporaryNames : List Name := ["NamedTemporaryFile", "TemporaryDirectory", "gettempdir", "mkdtemp"]

/-- The directory for temporary files, and a directory in it. To see whether
files can be made in a directory, one is made there, under a name of its own.
A name that is taken is tried again with other characters. What a `try` here
guards is a call of a function that says `raises`. -/
def temporaryDirectorySource : String := "
def _temporaryRoot() -> String:
    _ = _temporaryName()
    for x in [\"$TMPDIR\", \"$TEMP\", \"$TMP\"]:
        var path = _pathVariables(x)
        if path != x and _pathIsDirectory(path):
            return path
    return \"/tmp\"

def _temporaryPlace(dir: Optional[String]) -> String:
    return dir.value() if dir else _temporaryRoot()

def _temporaryMake(path: String) raises:
    _directoryMake(path, 448)

def _temporaryOpen(path: String, mode: String) raises -> Int:
    return _fileOpen(path, mode)

def _temporaryClose(file: Int, path: String, deletes: Bool) raises:
    _fileClose(file)
    if deletes:
        _fileRemove(path)

def _temporaryClear(path: String) raises:
    _treeRemove(path)

def _temporaryDirectory(suffix: String, prefix: String, dir: Optional[String]) raises -> String:
    var place = _temporaryPlace(dir)
    if not place.endswith(\"/\"):
        place += \"/\"
    for _ in range(10000):
        var path = place + prefix + _temporaryName() + suffix
        try:
            _temporaryMake(path)
            return path
        except:
            pass
    raise Error(\"Failed to create temporary file\")
"

/-- The functions and types of `std.tempfile`. A file closes and goes when it
dies, unless `delete` does not hold. -/
def temporarySources : List (Name × String) := [
  ("gettempdir", "
def gettempdir() -> Optional[String]:
    return _temporaryRoot()
"),
  ("mkdtemp", "
def mkdtemp(suffix: String = \"\", prefix: String = \"tmp\", dir: Optional[String] = None) raises -> String:
    return _temporaryDirectory(suffix, prefix, dir)
"),
  ("TemporaryDirectory", "
struct TemporaryDirectory:
    var name: String
    var _ignores: Bool

    def __init__(out self, suffix: String = \"\", prefix: String = \"tmp\", dir: Optional[String] = None, ignore_cleanup_errors: Bool = False) raises:
        self._ignores = ignore_cleanup_errors
        self.name = _temporaryDirectory(suffix, prefix, dir)

    def __enter__(self) -> String:
        return self.name

    def __exit__(self) raises:
        try:
            _temporaryClear(self.name)
        except e:
            if not self._ignores:
                raise e^

    def __exit__(self, err: Error) raises -> Bool:
        try:
            _temporaryClear(self.name)
        except:
            pass
        return False
"),
  ("NamedTemporaryFile", "
struct NamedTemporaryFile(Movable):
    var _file: Int
    var _deletes: Bool
    var name: String

    def __init__(out self, mode: String = \"w\", name: Optional[String] = None, suffix: String = \"\", prefix: String = \"tmp\", dir: Optional[String] = None, delete: Bool = True) raises:
        var place = _temporaryPlace(dir)
        self._deletes = delete
        self.name = \"\"
        if name:
            self.name = name.value()
        else:
            for _ in range(10000):
                self.name = place + \"/\" + prefix + _temporaryName() + suffix
                if not (_pathIsFile(self.name) or _pathIsDirectory(self.name)):
                    break
        try:
            self._file = _temporaryOpen(self.name, mode)
        except:
            raise Error(\"Failed to create temporary file\")

    def __deinit__(deinit self):
        try:
            _temporaryClose(self._file, self.name, self._deletes)
        except:
            pass

    def __enter__(var self) -> Self:
        return self^

    def close(deinit self) raises:
        _temporaryClose(self._file, self.name, self._deletes)

    def read(self, size: Int = -1) raises -> String:
        return _fileRead(self._file, size, \"read\")

    def read_bytes(self, size: Int = -1) raises -> List[UInt8]:
        return _fileReadBytes(self._file, size, \"read\")

    def seek(self, offset: Int, whence: UInt8 = 0) raises -> UInt64:
        return _fileSeek(self._file, offset, whence)

    def write(mut self, text: String):
        _fileWrite(self._file, text)

    def write_bytes(mut self, bytes: Span[UInt8, _]):
        _fileWriteBytes(self._file, List(bytes))
")]

/-- The text `file` of a temporary file, with its open file in the field `_file_handle` if the program `names` it. -/
def temporaryWith (names : Bool) (file : String) : String :=
  if !names then file else
  (file.replace "    var _file: Int\n" "    var _file: Int\n    var _file_handle: FileHandle\n").replace
    "            raise Error(\"Failed to create temporary file\")\n"
    "            raise Error(\"Failed to create temporary file\")\n        self._file_handle = FileHandle(_number=self._file)\n"

end MojoGrimoire.Parse
