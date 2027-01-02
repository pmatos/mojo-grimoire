import MojoGrimoire.Driver.Main

/-!
Tests of the types of file descriptors, `Pipe` and the constants of files (#2509). The rules are checked
by the probes of `tests/sweep/file-descriptors/`, `pipes/`, `descriptor-owners/` and `file-constants/`;
this is one test of each part. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.Descriptors

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What a `main` with `body` after the lines `before` prints, or the class of its error. -/
private def result (body : List String) (before : List String := []) : Except String (List String) :=
  let source := "\n".intercalate (before ++ ["def main() raises:"] ++ body.map ("    " ++ ·)) ++ "\n"
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error _ => .error "none"
  | .ok prog => match (runIn prog {} 100000).1 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

private def prints (out body : List String) (before : List String := []) : Bool :=
  (result body before).toOption == some out

private def rejected (error : String) (body : List String) (before : List String := []) : Bool :=
  match result body before with
  | .error e => e == error
  | .ok _ => false

/-- What such a program prints before it fails. -/
private def failedOutput (body before : List String) : List String :=
  match parseSubset ("\n".intercalate (before ++ ["def main() raises:"] ++ body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => match (runIn prog {} 100000).1 with
    | .failed _ out => out
    | _ => []
  | .error _ => []

/-- Whether such a program is outside the subset. -/
private def leaves (body : List String) : Bool :=
  match parseSubset ("\n".intercalate (["def main() raises:"] ++ body.map ("    " ++ ·)) ++ "\n") with
  | .ok prog => ((runIn prog {} 100000).1 matches .outside ..)
  | .error _ => false

private def io : List String := ["from std.io import FileDescriptor", "from std.os import Pipe", "from std.sys import stdout"]

-- What goes to the number 1 stands among what `print` prints, unless another file has this number.
#guard prints ["a", "b", "c"] ["print(\"a\")", "var r = RawFileDescriptor(1)", "r.write(\"b\\n\")", "print(\"c\")"]
#guard prints ["a"] ["print(\"a\")", "RawFileDescriptor(1).close()", "var f = open(\"o\", \"w\")", "print(\"b\")", "f^.close()"]

-- An owner must be ended, and only a view or an owner is what `print` takes.
#guard rejected "missingExplicitDestruction" ["var f = FileDescriptor(copy_borrowed=stdout)"] io
#guard prints ["a"] ["var f = FileDescriptor(copy_borrowed=stdout)", "print(\"a\", file=f)", "f^.close()"] io
#guard rejected "typeMismatch" ["print(\"a\", file=RawFileDescriptor(1))"]
#guard rejected "notPrintable" ["print(stdout, file=RawFileDescriptor(1))"] io

-- A view of a number has the origin that brackets give, and no other.
#guard prints ["a"] ["print(\"a\", file=BorrowedFileDescriptor[ImmStaticOrigin](unsafe_from_raw=RawFileDescriptor(1)))"]
#guard rejected "noMatchingInit" ["print(\"a\", file=BorrowedFileDescriptor(unsafe_from_raw=RawFileDescriptor(1)))"]

-- Inside the brackets of another type a view names its origin, which only the type of a parameter may leave open.
private def takes (type : String) : List String := [s!"def f(x: {type}):", "    pass"]
private def view : String := "BorrowedFileDescriptor"
#guard rejected "typeMismatch" ["pass"] (takes s!"List[{view}]")
#guard rejected "typeMismatch" ["pass"] (takes s!"Optional[{view}]")
#guard prints [] ["pass"] (takes s!"List[{view}[_]]")
#guard prints [] ["pass"] (takes "Optional[Pointer[Int, _]]")
#guard rejected "typeMismatch" [s!"var x: Optional[{view}[_]] = None"]
#guard rejected "typeMismatch" ["pass"] [s!"def f() -> List[{view}[_]]:", "    return []"]
#guard rejected "invalidType" ["pass"] [s!"def f() -> {view}[_]:", "    return stdout"]
#guard rejected "typeMismatch" [s!"f[{view}]()"] ["def f[T: AnyType]():", "    pass"]
#guard rejected "typeMismatch" ["pass"] (s!"comptime V = {view}" :: takes "List[V]")
#guard rejected "unknownVariable" ["var x: Optional[Pointer[Nope, _]] = None"]
#guard rejected "noMatchingInit" [s!"print(size_of[{view}]())"] ["from std.sys import size_of"]
#guard prints ["4"] [s!"print(size_of[{view}[ImmStaticOrigin]]())"] ["from std.sys import size_of"]

-- A view whose brackets name a variable uses it where it is given to a call, and at its end unless registers hold it.
private def named (struct : String) : List String := ["struct D:", "    def __init__(out self):", "        pass",
  "    def __deinit__(deinit self):", "        print(\"del\")", s!"struct V[o: ImmOrigin]({struct}):", "    var n: Int",
  "    def __init__(out self, n: Int):", "        self.n = n", "def f(v: V[_]) -> Int:", "    return v.n"]
private def use (e : String) : List String := ["var a = D()", "print(\"start\")", e, "print(\"end\")"]
#guard prints ["start", "del", "1", "end"] (use "print(f(V[origin_of(a)](1)))") (named "TrivialRegisterPassable")
#guard prints ["del", "start", "1", "end"] (use "print(V[origin_of(a)](1).n)") (named "TrivialRegisterPassable")
#guard prints ["del", "start", "end"] (use "_ = V[origin_of(a)](1)") (named "TrivialRegisterPassable")
#guard prints ["start", "del", "end"] (use "_ = V[origin_of(a)](1)") (named "Movable")
#guard prints ["start", "del", "end"] (use "var v = V[origin_of(a)](1)") (named "TrivialRegisterPassable")
#guard rejected "uninitializedUse" ["var a = D()", "var b = a^", "print(f(V[origin_of(a)](1)))"] (named "TrivialRegisterPassable")
#guard rejected "partiallyDestroyed" ["var a = D()", "var b = a^", "var v = V[origin_of(a)](1)"] (named "TrivialRegisterPassable")

-- A default value and a constant may be an output.
#guard prints ["a"] ["say(\"a\")"] (io ++ ["def say(t: String, to: BorrowedFileDescriptor = stdout):", "    print(t, file=to)"])
#guard prints ["a"] ["print(\"a\", file=OUT)"]
  ["comptime OUT = BorrowedFileDescriptor[ImmStaticOrigin](unsafe_from_raw=RawFileDescriptor(1))"]

-- A pipe, and one with a closed end.
#guard prints ["2 [97, 98, 0]"] ["var p = Pipe()", "p.write_bytes(\"ab\".as_bytes())", "var b = List[UInt8](length=3, fill=0)",
  "print(p.read_bytes(b), b)"] io
#guard prints ["Can not write from read only side of pipe"] ["var p = Pipe()", "p.set_input_only()", "try:",
  "    p.write_bytes(\"ab\".as_bytes())", "except e:", "    print(e)"] io

-- What C holds, and an error that leaves `main`, go to what has the numbers 1 and 2 at the end.
#guard prints ["a"] ["print(\"a\")", "_ = external_call[\"puts\", c_int](\"held\".as_c_string_span())",
  "_ = external_call[\"dup2\", c_int](c_int(2), c_int(1))"] ["from std.ffi import external_call, c_int"]
#guard (failedOutput ["_ = external_call[\"dup2\", c_int](c_int(1), c_int(2))", "raise Error(\"no\")"]
  ["from std.ffi import external_call, c_int"]).getLast? == some "Unhandled exception caught during execution: no"

-- The report of a failed check has addresses of the machine, also in a function for the end.
#guard match parseSubset ("\n".intercalate ["from std.ffi import external_call, c_int", "def last() abi(\"C\"):", "    var xs = [1, 2]",
    "    print(xs[len(xs)])", "def main():", "    _ = external_call[\"atexit\", c_int](last)",
    "    _ = external_call[\"dup2\", c_int](c_int(1), c_int(2))"] ++ "\n") with
  | .ok prog => match (runIn prog {} 100000).1 with
    | .outside .. => true
    | _ => false
  | .error _ => false

-- The memory of an empty optional number holds -1.
#guard prints ["-1", "True 6"] ["var o = Optional[RawFileDescriptor]()", "var p = Pointer(to=o).unsafe_bitcast[Int32]()", "print(p[])",
  "p[] = 6", "print(o.__bool__(), o.value()._value)"]

-- Memory of numbers can be seen as optional pairs, and what an empty pair writes beside its number has no value.
#guard prints ["True", "[3, 4]", "-1 False", "[-1, 6]"] ["var raw = List[Int32](length=2, fill=9)",
  "var o = raw.unsafe_ptr().unsafe_bitcast[Optional[Tuple[RawFileDescriptor, Int32]]]()", "print(o[].__bool__())",
  "o[] = (RawFileDescriptor(3), Int32(4))", "print(raw)", "o[] = None", "print(raw[0], o[].__bool__())",
  "raw[1] = 6", "print(raw)"]
#guard leaves ["var raw = List[Int32](length=2, fill=9)", "var o = raw.unsafe_ptr().unsafe_bitcast[Optional[Tuple[RawFileDescriptor, Int32]]]()",
  "o[] = None", "print(raw[1])"]

-- C has the number of a pipe at its last use while the pipe is open, and a new value ends the pipe first.
#guard prints ["21", "-1"] ["var p = Pipe()", "print(external_call[\"dup2\", c_int](p.fd_out.value()._value, c_int(21)))",
  "var q = Pipe()", "print(external_call[\"dup2\", c_int](c_int(q.fd_out.value()._value), c_int(22)))"]
  (io ++ ["from std.ffi import external_call, c_int"])

-- The library calls `fcntl` with two fixed arguments to make a pipe.
#guard rejected "conflictingSignature" ["var p = Pipe()", "print(external_call[\"fcntl\", c_int](c_int(1), c_int(1)))"]
  (io ++ ["from std.ffi import external_call, c_int"])

-- `write` of a descriptor calls C's `write`, as `print` does, and nothing else. Only a checked number also calls what ends a run.
#guard rejected "conflictingSignature" ["var out = stdout", "out.write(\"a\")", "print(external_call[\"write\", Int](1, 0, 0))"]
  (io ++ ["from std.ffi import external_call, c_int"])
-- It calls nothing for a struct that writes nothing.
#guard prints [] ["var out = stdout", "out.write()", "out.write(Silent())", "if external_call[\"labs\", Int](1) == 0:",
  "    _ = external_call[\"write\", Float64](1.5)"]
  (io ++ ["from std.ffi import external_call, c_int", "struct Silent(Writable):", "    def __init__(out self):", "        pass",
    "    def write_to(self, mut writer: Some[Writer]):", "        pass"])
#guard rejected "conflictingSignature" ["var raw = RawFileDescriptor(1)", "_ = external_call[\"close\", c_int](Int(raw._value))"]
  (io ++ ["from std.ffi import external_call, c_int"])

-- An empty pair never ends what its other element holds.
#guard prints ["False", "after"] ["var o = Optional((RawFileDescriptor(unsafe_unchecked_value=-1), Tag()))", "print(o.__bool__())",
  "_ = o^", "print(\"after\")"] ["struct Tag(Movable):", "    def __init__(out self):", "        pass", "    def __deinit__(deinit self):",
  "        print(\"end\")"]

-- The number -1 is that of no file.
#guard prints ["False True"] ["var o = Optional(RawFileDescriptor(unsafe_unchecked_value=-1))",
  "print(Bool(o), Bool(Optional(RawFileDescriptor(0))))"]

-- It stands for none however the number came to be that, in a tuple too, unless a text or a list there has more to spare.
#guard prints ["False"] ["var o = Optional(RawFileDescriptor(3))", "o.value()._value = -1", "print(Bool(o))"]
#guard prints ["False True True"] ["var none = RawFileDescriptor(unsafe_unchecked_value=-1)", "var some = RawFileDescriptor(1)",
  "print(Bool(Optional((none, some))), Bool(Optional((some, none))), Bool(Optional((none, \"a\"))))"]

-- A struct of the program is no type of the library, whatever its fields are called.
#guard prints ["8 16 True"] ["print(size_of[Conn](), size_of[Optional[Conn]](), Bool(Optional(Conn(-1))))"]
  ["from std.sys import size_of", "struct Conn(Copyable, Movable):", "    var _fd: Int", "    def __init__(out self, n: Int):", "        self._fd = n"]

-- `flush` is a `Bool`, which is evaluated in its place.
#guard rejected "typeMismatch" ["print(\"a\", file=stdout, flush=1)"] io
#guard rejected "unknownVariable" ["print(\"a\", file=stdout, flush=1, sep=nothing)"] io
#guard prints ["1", "2", "a"] ["print(\"a\", flush=say(1) == 1, file=out())"]
  (io ++ ["def say(n: Int) -> Int:", "    print(n)", "    return n",
    "def out() -> BorrowedFileDescriptor[ImmStaticOrigin]:", "    print(2)", "    return stdout"])

-- Flushing leaves the file alone: its position, and where it is written (D-0045).
#guard prints ["bc", "Xbcdef"] ["var f = open(\"a\", \"rw\")", "f.write(\"abcdef\")", "_ = f.seek(1)", "print(end=\"\", file=f, flush=True)",
  "print(f.read(2))", "_ = f.seek(0)", "f.write(\"X\")", "_ = f.seek(0)", "print(f.read())"]

-- A pipe that nobody can read ends the program, whoever writes and when, and one with no room is outside the subset.
private def ends (body : List String) : Option (Outcome) :=
  let source := "\n".intercalate (["from std.ffi import external_call, c_int", "def main() raises:", "    var fds = List[Int32](length=2, fill=0)",
    "    _ = external_call[\"pipe\", c_int](fds.unsafe_ptr())", "    var b = List[UInt8](length=65536, fill=65)", "    var t = String(\"held\")"] ++
    body.map ("    " ++ ·)) ++ "\n"
  (parseSubset source).toOption.map fun prog => (runIn prog {} 100000).1

private def closes : String := "_ = external_call[\"close\", c_int](fds[0])"
private def holds : List String := ["_ = external_call[\"dup2\", c_int](fds[1], c_int(1))", "_ = external_call[\"puts\", c_int](t.as_c_string_span())"]

#guard ends [closes, "print(external_call[\"write\", Int](fds[1], b.unsafe_ptr(), 3))"] matches some (.failed (.exited 141) [])
#guard ends (closes :: holds) matches some (.failed (.exited 141) [])
#guard ends (closes :: holds ++ ["raise Error(\"end\")"]) matches some (.failed (.exited 141) [])
#guard ends holds matches some (.finished [])
#guard ends ("print(external_call[\"write\", Int](fds[1], b.unsafe_ptr(), 65536))" :: holds) matches some (.outside _ ["65536"])

-- How many numbers there are from 1024 on depends on the machine.
#guard ends ["print(external_call[\"fcntl\", c_int](c_int(1), c_int(0), c_int(1023)))"] matches some (.finished ["1023"])
#guard ends ["print(external_call[\"fcntl\", c_int](c_int(1), c_int(0), c_int(1024)))"] matches some (.outside ..)
#guard ends ["print(external_call[\"fcntl\", c_int](c_int(77), c_int(0), c_int(1024)))"] matches some (.finished ["-1"])

-- The constants have their values.
#guard prints ["577 True"] ["print(O_WRONLY | O_CREAT | O_TRUNC, S_ISREG(S_IFREG | 0o644))"]
  ["from std.io.file import O_CREAT, O_TRUNC, O_WRONLY", "from std.stat import S_IFREG, S_ISREG"]

-- One that a struct or a function also declares has its value elsewhere.
#guard prints ["5 32768"] ["print(K.S_IFREG, S_IFREG)"] ["from std.stat import S_IFREG", "struct K:", "    comptime S_IFREG = 5"]

end MojoGrimoireTest.Parse.Descriptors
