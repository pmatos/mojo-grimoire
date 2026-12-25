import MojoGrimoire.Driver.Main

/-!
Tests of the subscripts of a constant (#1814), from the probes `ks_*` of
`tests/sweep/comptime/`. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.ConstantSubscripts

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

-- Several indices and one by keyword, known or not.
#guard prints "struct P(TrivialRegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, *, at: Int) -> Int:
        return at + self.n

    def __getitem__(self, i: Int, j: Int) -> Int:
        return self.n * i + j


def main():
    comptime m = P(5)
    var i = 2
    print(m[at=3], m[at=i], m[2, 3], m[i, 3])
"
  ["8 7 13 13"]

#guard prints "struct P(TrivialRegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, *, at: Int) -> Int:
        return at + self.n

    def __getitem__(self, i: Int, j: Int) -> Int:
        return self.n * i + j


def main():
    comptime m = P(5)
    comptime y = m[at=3]
    comptime z = m[2, y]
    print(y, z)
"
  ["8 18"]

#guard rejected "struct P(TrivialRegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, *, at: Int) -> Int:
        return at + self.n

    def __getitem__(self, i: Int, j: Int) -> Int:
        return self.n * i + j


def main():
    comptime m = P(5)
    print(m[bt=4])
"
  "noMatchingMethod" "main"

#guard rejected "struct P(TrivialRegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, *, at: Int) -> Int:
        return at + self.n

    def __getitem__(self, i: Int, j: Int) -> Int:
        return self.n * i + j


def main():
    comptime m = P(5)
    print(m[1, 2, 3])
"
  "noMatchingMethod" "main"

-- A value that has no getter, and cannot be copied either.
#guard rejected "struct E:
    def __init__(out self):
        pass


def main():
    comptime e = E()
    print(e[at=1])
"
  "notAList" "main"

#guard rejected "def main():
    comptime l: List[Int] = [1, 2, 3]
    print(l[1, 2])
"
  "noMatchingMethod" "main"

-- A function without parameters is no value with a subscript.
#guard rejected "def f(x: Int) -> Int:
    return x


def main():
    comptime n = 2
    print(f[at=1](n))
"
  "unexpectedKeyword" "main"

-- A tuple takes one index, whether it is a constant or not.
#guard rejected "def main():
    comptime t = (1, 2)
    print(t[0, 1])
"
  "arityMismatch" "main"

#guard rejected "def main():
    var t = (1, 2)
    print(t[at=1])
"
  "unexpectedKeyword" "main"

#guard rejected "def main():
    var t = (1, 2)
    t[0, 1] = 5
    print(t[0])
"
  "arityMismatch" "main"

#guard rejected "def main():
    var b = True
    print(b[1, 2])
"
  "notAList" "main"

end MojoGrimoireTest.Comptime.ConstantSubscripts
