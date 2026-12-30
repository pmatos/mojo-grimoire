import MojoGrimoire.Core.Syntax

/-!
An open file of the library, `FileHandle` (#1821), in the language itself
(`MojoGrimoire.Parse.withInput`). Its number is an `Int`, and the members that few
programs name are added for those (#2509).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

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
        _descriptorCloseTyped(self._file)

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
def handleBytesSource : String := "
    def write_bytes(mut self, bytes: Span[UInt8, _]):
        _fileWriteBytes(self._file, List(bytes))

    def write_all(mut self, bytes: Span[UInt8, _]) raises IOError:
        _fileWriteAllTyped(self._file, List(bytes))

    def write_once(mut self, bytes: Span[UInt8, _]) raises IOError -> Int:
        _fileWriteAllTyped(self._file, List(bytes))
        return len(bytes)
"

/-- The method of an open file that gives its number. -/
def handleNumberSource : String := "
    def _get_raw_fd(self) -> RawFileDescriptor:
        return RawFileDescriptor(unsafe_unchecked_value=Int32(self._file))
"

/-- The text `handle` of an open file with what the names `names` of a program ask for: its field `_fd`, which
is the owner of its number, and that a temporary file has it in the field `_file_handle`. -/
def handleWith (names : Name → Bool) (handle : String) : String :=
  let numbered := if !names "_file_handle" then handle else handle ++ "
    def __init__(out self, *, _number: Int):
        self._file = _number
"
  if !names "_fd" then numbered else
  let ends := "        _ = self._fd^.unsafe_into_raw()\n"
  (((numbered.replace "    var _file: Int\n" "    var _file: Int\n    var _fd: FileDescriptor\n").replace
    "(path, mode)\n" "(path, mode)\n        self._fd = FileDescriptor(unsafe_raw_fd=RawFileDescriptor(unsafe_unchecked_value=Int32(self._file)))\n").replace
    "= _number\n" "= _number\n        self._fd = FileDescriptor(unsafe_raw_fd=RawFileDescriptor(unsafe_unchecked_value=Int32(_number)))\n").replace
    "        _fileClose(self._file)\n" ("        _fileClose(self._file)\n" ++ ends) |>.replace
    "        _descriptorCloseTyped(self._file)\n" "        var number = self._file\n        _ = self._fd^.unsafe_into_raw()\n        _descriptorCloseTyped(number)\n"

end MojoGrimoire.Parse
