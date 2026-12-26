import MojoGrimoire.Driver.Main

/-!
Tests of what generic code may pass and return, and of the places of calls (#2057, #1946). The
rules are checked by the probes of `tests/sweep/associated-types/`, `tests/sweep/comptime-params/`,
`tests/sweep/trait-inheritance/` and `tests/sweep/reflection/`; this is one test of each
part. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Signatures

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

-- A list of a member that a trait fixes is no list of its type.
#guard rejected "trait D:
    comptime E = Int
def h[X: D](a: List[X.E]) -> Int:
    return len(a)
def g[X: D](n: List[Int]) -> Int:
    return h[X](n)
def main():
    print(1)
" "typeMismatch"
#guard prints "trait D:
    comptime E = Int
struct A(D):
    pass
def h[X: D](a: List[X.E]) -> Int:
    return len(a)
def main():
    print(h[A]([1, 2]))
" ["2"]
-- The initializer of the fields takes no literal for such a member.
#guard rejected "trait D:
    comptime E = Int
@fieldwise_init
struct W[X: D]:
    var v: Self.X.E
def g[X: D]() -> W[X]:
    return W[X](v=3)
def main():
    print(1)
" "noMatchingInit"
-- The bounds of a parameter are proved together in a signature.
#guard rejected "struct W[E: Writable & Copyable]:
    def __init__(out self):
        pass
def f[T: Copyable]() -> W[T] where conforms_to(T, Writable):
    return W[T]()
def main():
    print(1)
" "unprovenConstraint"
#guard prints "struct W[E: Writable & Copyable]:
    def __init__(out self):
        pass
def f[T: Copyable]() -> W[T] where conforms_to(T, Writable & Copyable):
    return W[T]()
def main():
    print(1)
" ["1"]
-- What the signature of a method of a trait cannot have, after the errors of bodies.
#guard rejected "trait P:
    def f[n: Int](self) -> Int where n > 0:
        ...
def main():
    print(zz)
" "unknownVariable"
#guard rejected "trait P:
    def r(self, a: Self) -> ref[a] Int:
        ...
def main():
    print(1)
" "escapingReference"
#guard rejected "trait P:
    pass
def r[T: P](x: T) -> ref[x] T:
    return x
def main():
    print(1)
" "escapingReference"
-- `call_location` in one of several functions and in an initializer.
#guard prints "from std.reflection import call_location
struct Z:
    var n: Int
    @inline(.always)
    def __init__(out self, a: Int):
        self.n = call_location().line()
    def __init__(out self):
        self.n = 1
def main():
    print(Z(1).n, Z().n)
" ["10 1"]
-- A struct with a method named as one of a vector.
#guard prints "@fieldwise_init
struct V[dt: DType]:
    var x: Scalar[Self.dt]
    def cast[to: DType](self) -> V[to]:
        return V[to](self.x.cast[to]())
def main():
    print(V[DType.float32](2.5).cast[DType.int8]().x)
" ["2"]

end MojoGrimoireTest.Comptime.Signatures
