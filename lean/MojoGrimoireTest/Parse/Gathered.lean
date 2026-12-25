import MojoGrimoire.Driver.Main

/-!
Tests of the length of an array, `a.length` (#1332), of the lists made of any
iterable (#1891), and of parameters in brackets that are string literals
(#1814). The rules are checked by the probes of `tests/sweep/array-length/`,
`tests/sweep/list-members/` and `tests/sweep/comptime-params/`. Each verdict is
the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.Gathered

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error e.message
  | .error (.outside o) => .error o.message
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def fails (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

-- The type gives the length: `a` is not read, but `f` still runs.
#guard prints "def f() -> Array[Int, 3]:
    print(\"f\")
    return [1, 2, 3]
def main():
    var a: Array[Int, 2]
    print(a.length, Array[Bool, 4].length)
    print(f().length)
" ["2 4", "f", "3"]

-- It is a constant where compile-time code asks for it.
#guard prints "def f[n: Int](a: Array[Int, n]):
    comptime for i in range(a.length):
        print(a[i] + n)
def main():
    f([5, 6])
" ["7", "8"]

#guard fails "def main():
    var a: Array[Int, 2] = [1, 2]
    a.length = 3
" "immutablePlace"

#guard fails "def main():
    var a: Array[Int, 2] = [1, 2]
    var x: Float64 = a.length
" "typeMismatch"

#guard prints "def main():
    var d = {1: 2, 3: 4}
    print(List(range(3)), List(d), List(d.values()), List[Int](reversed(range(2))))
    print(List(Optional(5)), List(iterable=range(1)), len(List(d.items())))
" ["[0, 1, 2] [1, 3] [2, 4] [1, 0]", "[5] [0] 2"]

-- The elements must have the type written, and some types give none.
#guard fails "def main():
    print(List[UInt8](range(3)))
" "noMatchingInit"

#guard fails "def main():
    var a = List(3)
" "noMatchingInit"

#guard prints "def f[s: StringLiteral]() -> String:
    comptime if s == \"a\":
        return \"first\"
    else:
        return String(s)
def main():
    print(f[\"a\"](), f[\"b\"]())
" ["first b"]

end MojoGrimoireTest.Parse.Gathered
