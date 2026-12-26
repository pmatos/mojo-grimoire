import MojoGrimoire.Driver.Main

/-!
Tests of files and outputs as writers, of the methods that write and read bytes, and of
the parts of a path (#1821). The rule is checked by the probes `file_*`, `path_parts` and
`print_file` of `tests/sweep/input/` and `given_lists` of `tests/sweep/views/`; this is one
test of each part of it. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.FileWriters

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error s!"syntax: {e.message}"
  | .error (.outside o) => .error s!"outside: {o.message}"
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def rejected (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

/-- A program with a `main` that opens the file `f` and then runs `body`. -/
private def withFile (body : String) (before := "") : String :=
  before ++ s!"def main() raises:
    var f = open(\"o.txt\", \"w\")
    {body}
"

/-- The text of the file, at the end of a program of `withFile`. -/
private def content : String := "\n    f^.close()\n    print(open(\"o.txt\", \"r\").read())"

-- A list of bytes converts to a view of them, and a text does not.
#guard prints (withFile ("f.write_bytes([Byte(97), Byte(98)])" ++ content)) ["ab"]
#guard prints (withFile ("f.write_all([Byte(97)])\n    f.write_string(\"b\")" ++ content)) ["ab"]
#guard rejected (withFile "f.write_bytes(\"ab\")") "typeMismatch"

-- A file that is not open for writing makes `write_all` raise.
#guard prints (withFile "f^.close()
    try:
        var g = open(\"o.txt\", \"r\")
        g.write_all([Byte(97)])
    except e:
        print(e)") ["write: Bad file descriptor (os error 9)"]

-- `read` fills a buffer from its start and says how much it read.
#guard prints (withFile "f.write(\"hello\")
    f^.close()
    var b = List[Byte](length=4, fill=0)
    var g = open(\"o.txt\", \"r\")
    print(g.read(b), b)
    print(g.read(b), b)") ["4 [104, 101, 108, 108]", "1 [111, 101, 108, 108]"]

/-- A function that takes a writer of any type. -/
private def shows : String := "def show(mut w: Some[Writer]): w.write(\"a\", 1)\n"

-- A file and an output are writers. The name `stdout` itself cannot change.
#guard prints (withFile ("show(f)" ++ content) shows) ["a1"]
#guard prints (withFile "var o = stdout\n    show(o)\n    print()" ("from std.sys import stdout\n" ++ shows)) ["a1"]
#guard rejected (withFile "show(stdout)" ("from std.sys import stdout\n" ++ shows)) "immutablePlace"

-- A function that names the type of its writer is generic.
#guard prints (withFile "show(f)" "from std.reflection import reflect
def show[W: Writer](mut w: W): print(reflect[W].name())
") ["std.io.file.FileHandle"]

-- `print` takes a file or an output, and no other writer. Errors of its values come first.
#guard rejected (withFile "print(1, file=3)") "typeMismatch"
#guard rejected (withFile "print(nope, file=3)") "unknownVariable"
#guard rejected (withFile "print(1, sep=3, file=f)") "typeMismatch"

-- A variable `stdout` hides the output to the end of its block.
#guard prints (withFile "var stdout = 3\n    print(stdout)" "from std.sys import stdout\n") ["3"]
#guard rejected (withFile "stdout = 3" "from std.sys import stdout\n") "immutablePlace"

-- A file has no iterator.
#guard rejected (withFile "for x in f: print(x)") "missingMethod"

/-- A program that prints `shown` of the path `p`. -/
private def ofPath (shown : String) : String := s!"from std.pathlib import Path
def main() raises:
    var p = Path(\"/a/b.txt\")
    print({shown})
"

-- The parts of a path are views of its text.
#guard prints (ofPath "p.parts(), len(p.parts())") ["[, a, b.txt] 3"]
#guard rejected (ofPath "p.parts(1)") "arityMismatch"

/-- A program that gives `list` to a function of a view that is declared as `view`. -/
private def given (list : String) (view := "Span") : String := s!"def count(b: {view}[Int, _]) -> Int: return len(b)
def main():
    var l = [1, 2]
    print(count({list}))
"

-- A new list converts to a view that only reads its elements.
#guard ["List[Int](length=2, fill=0)", "l.copy()", "l^", "[x for x in range(2)]"].all fun l => prints (given l) ["2"]
#guard rejected (given "List[Int]()" "MutSpan") "typeMismatch"
#guard rejected (given "[]") "typeMismatch"

end MojoGrimoireTest.Parse.FileWriters
