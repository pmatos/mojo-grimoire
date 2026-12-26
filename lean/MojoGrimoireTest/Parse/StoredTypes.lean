import MojoGrimoire.Driver.Main

/-!
Tests of the type that a stored value is expected to have: of a conditional
that a subscript stores (#1753, `st_*` of `tests/sweep/ternary-types/`), and of
a number that fills a vector (#1813, `fl_*` of `tests/sweep/simd/`). Each
verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.StoredTypes

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error and the
declaration that it is in. -/
private def result (source : String) : Except (String × String) (List String) :=
  let bad (r : Rejection) := .error (CheckError.className r.error, r.decl)
  match parseSubset source with
  | .error (.rejected r) => bad r
  | .error (.syntax e) => .error ("syntax", e.message)
  | .error (.outside o) => .error ("outside", o.message)
  | .ok prog => match run prog 100000 with
    | .rejected r => bad r
    | .finished out => .ok out
    | _ => .error ("stopped", "")

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def rejected (source error decl : String) : Bool :=
  match result source with
  | .error e => e == (error, decl)
  | .ok _ => false

-- The type is that of the getter.
#guard prints "struct S:
    var v: UInt32

    def __init__(out self):
        self.v = 0

    def __getitem__(self, i: Int) -> UInt32:
        return self.v

    def __setitem__(mut self, i: Int, value: UInt32):
        self.v = value + UInt32(i)


def main():
    var s = S()
    var c = len(List[Int]()) == 0
    s[1] = 3 if c else 4
    print(s[0])
"
  ["4"]

#guard prints "def main():
    var v = SIMD[DType.uint8, 4](0)
    var c = len(List[Int]()) == 0
    v[1] = 3 if c else 4
    print(v)
"
  ["[0, 3, 0, 0]"]

-- A literal fills a vector that a call takes, and an `Int` does not.
#guard prints "def main():
    var xs = List[SIMD[DType.uint8, 4]](length=2, fill=1)
    xs.append(3)
    print(xs[1], xs[2])
"
  ["[1, 1, 1, 1] [3, 3, 3, 3]"]

#guard rejected "def main():
    var xs = List[SIMD[DType.uint8, 4]]()
    var n = 3
    xs.append(n)
    print(xs[0])
"
  "typeMismatch" "main"

end MojoGrimoireTest.Parse.StoredTypes
