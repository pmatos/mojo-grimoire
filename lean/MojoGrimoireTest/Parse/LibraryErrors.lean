import MojoGrimoire.Driver.Main

/-!
Tests of the library's own types of errors (#1918, #1821): which operation raises
which, what one can be asked, and how it is written. The rule is checked by the probes
`library_types_*` of `tests/sweep/typed-errors/` and `io_error*` of
`tests/sweep/input/`; this is one test of each part of it. Each verdict is the pinned
compiler's.
-/

namespace MojoGrimoireTest.Parse.LibraryErrors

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

/-- A program that prints `shown` of the error `e` of `body`. -/
private def caught (body shown : String) (imports := "") : String :=
  imports ++ s!"def main():
    var d = \{\"a\": 1}
    var o = Optional[Int](None)
    try:
        {body}
    except e:
        print({shown})
"

-- A missing key, an empty dictionary and an empty optional value, written and shown.
#guard prints (caught "print(d[\"b\"])" "e, repr(e)") ["DictKeyError[String]() DictKeyError[String]()"]
#guard prints (caught "print(d.pop(\"b\"))" "e") ["DictKeyError[String]()"]
#guard prints (caught "print(o[])" "e") ["EmptyOptionalError[SIMD[DType.int, 1]]()"]

-- They have no members, and do not compare.
#guard rejected (caught "print(d[\"b\"])" "e.key") "unknownAttribute"
#guard rejected (caught "print(d[\"b\"])" "e == e") "missingMethod"

-- Two different ones have the common type `Error`.
#guard prints (caught "print(d[\"b\"], o[])" "repr(e)") ["Error('EmptyOptionalError[SIMD[DType.int, 1]]()')"]

-- A handler names one that the program imports, and a function may raise one.
#guard prints "from std.collections.dict import DictKeyError
def f(n: Int) raises DictKeyError[Int] -> Int:
    if n < 0:
        raise DictKeyError[Int]()
    return n
def main():
    try:
        print(f(1), f(-1))
    except DictKeyError[Int] as e:
        print(\"key\", e)
" ["key DictKeyError[SIMD[DType.int, 1]]()"]

-- A struct of the program with such a name is another type.
#guard prints ("struct EmptyDictError:\n    var n: Int\n" ++ "def main():
    var d = Dict[Int, Int]()
    try:
        _ = d.popitem()
    except e:
        print(e)
") ["EmptyDictError()"]

-- An error on a file has a kind, and shows its parts.
#guard prints (caught "print(open(\"no.txt\", \"r\").read())" "e.kind(), e")
  ["IOErrorKind.not_found open no.txt: No such file or directory (os error 2)"]
#guard prints (caught "print(open(\"no.txt\", \"r\").read())" "repr(e)")
  ["IOError(operation='open', path='no.txt', errno=2, kind=IOErrorKind.not_found, message='No such file or directory')"]
#guard prints (caught "print(open(\"no.txt\", \"r\").read())" "e.kind() == .invalid_input") ["False"]
#guard rejected (caught "print(open(\"no.txt\", \"r\").read())" "e.errno") "unknownAttribute"
#guard rejected "from std.io import IOError\ndef main():\n    var e = IOError(\"x\")\n" "noMatchingInit"

end MojoGrimoireTest.Parse.LibraryErrors
