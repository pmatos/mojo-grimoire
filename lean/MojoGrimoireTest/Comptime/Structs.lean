import MojoGrimoire.Driver.Main

/-!
Tests of structs and traits with compile-time members (#1814): parameters of
a struct, constants of a struct and of a trait. The rule is checked by the
probes of `tests/sweep/generic-structs/`; this is one test of each part of
it. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Structs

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

-- A struct with a type and a value, each used in its methods.
#guard prints "struct Box[T: Copyable & Writable & Deinitable, n: Int](Movable):
    var xs: List[Self.T]
    comptime Twice = Self.n * 2
    def __init__(out self, x: Self.T):
        self.xs = List[Self.T]()
        for i in range(Self.n):
            self.xs.append(x.copy())
    def show(self):
        print(len(self.xs), self.xs[0], Self.Twice)
def main():
    var b = Box[String, 3](\"a\")
    b.show()
    var c = Box[Int, 2](5)
    c.show()
    print(Box[Int, 7].Twice)
"
  ["3 a 6", "2 5 4", "14"]

-- A constant that a trait asks for.
#guard prints "trait Shape:
    comptime Sides: Int
    def name(self) -> String:
        ...
struct Square(Shape, Movable):
    comptime Sides = 4
    def __init__(out self):
        pass
    def name(self) -> String:
        return \"square\"
def show[T: Shape](x: T):
    print(x.name(), T.Sides)
def main():
    show(Square())
"
  ["square 4"]

-- Instances with other values are other types.
#guard rejected "@fieldwise_init
struct V[n: Int](Movable):
    var x: Int
def f(v: V[2]):
    print(v.x)
def main():
    f(V[3](1))
"
  "typeMismatch" "main"

-- A static method and a constructor through the struct with its arguments.
#guard prints "struct P[n: Int](Movable):
    var x: Int
    def __init__(out self):
        self.x = Self.n
    @staticmethod
    def make() -> Int:
        return Self.n + 1
def main():
    var p = P[4]()
    print(p.x, P[5].make())
"
  ["4 6"]

end MojoGrimoireTest.Comptime.Structs
