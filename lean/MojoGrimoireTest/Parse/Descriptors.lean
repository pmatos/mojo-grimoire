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

-- A default value and a constant may be an output.
#guard prints ["a"] ["say(\"a\")"] (io ++ ["def say(t: String, to: BorrowedFileDescriptor = stdout):", "    print(t, file=to)"])
#guard prints ["a"] ["print(\"a\", file=OUT)"]
  ["comptime OUT = BorrowedFileDescriptor[ImmStaticOrigin](unsafe_from_raw=RawFileDescriptor(1))"]

-- A pipe, and one with a closed end.
#guard prints ["2 [97, 98, 0]"] ["var p = Pipe()", "p.write_bytes(\"ab\".as_bytes())", "var b = List[UInt8](length=3, fill=0)",
  "print(p.read_bytes(b), b)"] io
#guard prints ["Can not write from read only side of pipe"] ["var p = Pipe()", "p.set_input_only()", "try:",
  "    p.write_bytes(\"ab\".as_bytes())", "except e:", "    print(e)"] io

-- The number -1 is that of no file.
#guard prints ["False True"] ["var o = Optional(RawFileDescriptor(unsafe_unchecked_value=-1))",
  "print(Bool(o), Bool(Optional(RawFileDescriptor(0))))"]

-- The constants have their values.
#guard prints ["577 True"] ["print(O_WRONLY | O_CREAT | O_TRUNC, S_ISREG(S_IFREG | 0o644))"]
  ["from std.io.file import O_CREAT, O_TRUNC, O_WRONLY", "from std.stat import S_IFREG, S_ISREG"]

end MojoGrimoireTest.Parse.Descriptors
