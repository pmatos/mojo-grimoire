import MojoGrimoire.Driver.Main

/-!
Tests of the statements of compile time (#1814): `comptime if`, `comptime
for` and `comptime assert`. The rule is checked by the probes of
`tests/sweep/comptime-if/`; this is one test of each part of it. Each verdict
is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Statements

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

-- Only the chosen branch runs, and only its calls are made.
#guard prints "def bad[n: Int]() -> Int:
    comptime assert n > 5, \"small\"
    return n
def f[n: Int]():
    comptime if n > 5:
        print(bad[n]())
    elif n == 1:
        print(\"one\")
    else:
        print(\"few\")
def main():
    f[6]()
    f[1]()
    f[2]()
"
  ["6", "one", "few"]

-- The body of the loop once for each value, with what one pass declares.
#guard prints "def g[i: Int]() -> Int:
    return i * i
def main():
    comptime for i in range(1, 6, 2):
        var x = g[i]()
        print(i, x)
"
  ["1 1", "3 9", "5 25"]

-- A claim that fails.
#guard rejected "def f[n: Int]():
    comptime assert n > 5, \"small\"
    print(n)
def main():
    f[1]()
"
  "violatedConstraint" "f__v1"

-- Every branch is checked, also the one that never runs.
#guard rejected "def main():
    comptime if False:
        print(y)
    print(1)
"
  "unknownVariable" "main"

-- A branch on a parameter may leave a variable without a value.
#guard rejected "def f[n: Int]():
    var x: Int
    comptime if n > 0:
        x = 1
    print(x)
def main():
    f[1]()
"
  "uninitializedUse" "f"

-- A bound found by `conforms_to` serves the branch.
#guard prints "def show[T: AnyType](x: T):
    comptime if conforms_to(T, Writable):
        print(x)
    else:
        print(\"?\")
@fieldwise_init
struct S(Movable):
    var n: Int
def main():
    show(3)
    show(S(1))
"
  ["3", "?"]

-- Each branch of an initializer sets the field.
#guard prints "struct P[b: Bool](Movable):
    var m: Int
    def __init__(out self):
        comptime if Self.b:
            self.m = 1
        else:
            self.m = 2
def main():
    print(P[True]().m, P[False]().m)" ["1 2"]

-- What the chosen branch replaces dies where it begins, since the other keeps
-- it, unless the condition is known.
private def replacing (cond : String) : String := s!"struct S(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print(\"del\", self.n)
@fieldwise_init
struct P(Movable):
    var a: S
def f[b: Bool]():
    var p = P(S(1))
    print(\"x\")
    comptime if {cond}:
        print(\"b\")
        p.a = S(2)
    print(p.a.n)
def main():
    f[True]()"
#guard prints (replacing "b") ["x", "del 1", "b", "2", "del 2"]
#guard prints (replacing "True") ["del 1", "x", "b", "2", "del 2"]

-- A condition is what `Bool(c)` gives, and a tuple gives nothing.
#guard prints "def main():
    comptime L: List[Int] = [1]
    comptime if L and not \"\":
        print(1)
"
  ["1"]
#guard rejected "def main():
    comptime if (1, 2):
        print(1)
"
  "missingMethod" "main"

-- `range` takes its bounds by name, and what is after `else` runs once.
#guard prints "def main():
    comptime for i in range(end=5, start=1, step=3):
        print(i)
    else:
        print(\"e\")
"
  ["1", "4", "e"]

-- A chain of known comparisons is known.
#guard prints "comptime N: Int = 7
def main():
    var x: Int
    if 2 < N < 9:
        x = 1
    print(x)
"
  ["1"]

-- The running program does not go through a constant list.
#guard rejected "def main():
    comptime K: List[Int] = [1, 2]
    for x in K:
        print(x)
"
  "notMaterializable" "main"

end MojoGrimoireTest.Comptime.Statements
