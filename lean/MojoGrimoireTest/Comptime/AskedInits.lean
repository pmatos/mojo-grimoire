import MojoGrimoire.Driver.Main

/-!
Tests of the initializers that a trait asks for, of those beside a copy or a move, and
of constants that hold structs (#1689). Each expected outcome is the compiler's (the
pinned nightly), as `tests/sweep/defaults/` records it.
-/

namespace MojoGrimoireTest.Comptime.AskedInits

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

/-- A trait that asks for an initializer, a struct with another default value, and what
`X(…)` gives for a type parameter `X` with this trait. -/
private def asked (call : String) : String := s!"
trait Tr:
    def __init__(out self, a: Int = 6): ...
struct S(Tr):
    var n: Int
    def __init__(out self, a: Int = 7):
        self.n = a
def g[X: Tr]() -> X:
    return X({call})
def main():
    print(g[S]().n, S().n)"

-- The default value of the trait counts in a generic function, that of the struct outside.
#guard prints (asked "") ["6 7"]
#guard prints (asked "a=2") ["2 7"]
#guard rejected (asked "2, 3") "arityMismatch"

/-- A struct with an initializer that takes `copy` and one that takes `move`, each with
one parameter more. -/
private def rival (body : String) : String := s!"
struct S(Copyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self, k: Int = 2):
        self.n = copy.n + k
    def __init__(out self, *, deinit move: Self, k: Int = 2):
        self.n = move.n + k
def g[X: Movable](var x: X) -> X:
    var y = x^
    return y^
def main():
    var a = S(1)
    {body}"

-- A call that leaves out the parameter fits two initializers. The methods of the traits do not.
#guard rejected (rival "print(S(copy=a).n)") "ambiguousCall"
#guard rejected (rival "var b = a^") "ambiguousCall"
#guard prints (rival "print(S(copy=a, k=3).n)") ["4"]
#guard prints (rival "print(a.copy().n)") ["1"]

-- The elements of a constant neither move nor are copied when it is used.
#guard prints "
struct A(Copyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, copy: Self):
        self.n = copy.n + 10
    def __init__(out self, *, deinit move: Self):
        self.n = move.n + 100
comptime xs: List[A] = [A(3)]
def main():
    var ys = materialize[xs]()
    print(ys[0].n)" ["103"]

end MojoGrimoireTest.Comptime.AskedInits
