import MojoGrimoire.Driver.Main

/-!
Tests of compile-time values that nothing reads, and of a `flush` at compile time (#1814).
The rules are checked by the probes of `tests/sweep/comptime/`; this is one test of each part. Each
verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Unread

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

-- After the end of a path, a value that is not discarded is computed.
#guard rejected "def ev(i: Int) -> Int:
    var xs = [1, 2, 3]
    return xs[i]
def f[b: Bool]():
    comptime if b:
        return
    print(comptime (ev(7)) + 1)
def main():
    f[True]()
    print(1)
" "failedEvaluation"
#guard prints "def ev(i: Int) -> Int:
    var xs = [1, 2, 3]
    return xs[i]
def f[b: Bool]():
    comptime if b:
        return
    _ = comptime (ev(7))
def main():
    f[True]()
    print(1)
" ["1"]
#guard rejected "def ev(i: Int) -> Int:
    var xs = [1, 2, 3]
    return xs[i]
def f[b: Bool]():
    comptime if b:
        return
    if ev(1) > 1:
        comptime assert not b, \"bad\"
def main():
    f[True]()
    print(1)
" "violatedConstraint"
#guard rejected "def ev(i: Int) -> Int:
    var xs = [1, 2, 3]
    return xs[i]
def g(x: Int):
    print(x)
def f[b: Bool]():
    comptime if b:
        return
    g(comptime (ev(7)))
def main():
    f[True]()
    print(1)
" "failedEvaluation"

-- An argument that cannot be computed is an error where its parameter is read.
#guard prints "def ev(i: Int) -> Int:
    var xs = [1, 2, 3]
    return xs[i]
@fieldwise_init
struct P[n: Int](Movable):
    var a: Int
def main():
    var p = P[ev(7)](3)
    print(p.a)
" ["3"]
#guard rejected "def ev(i: Int) -> Int:
    var xs = [1, 2, 3]
    return xs[i]
@fieldwise_init
struct P[n: Int](Movable):
    var a: Int
    def g(self) -> Int:
        return Self.n
def main():
    var p = P[ev(7)](3)
    print(p.g())
" "failedEvaluation"
#guard rejected "def ev(i: Int) -> Int:
    var xs = [1, 2, 3]
    return xs[i]
@fieldwise_init
struct P[n: Int](Movable):
    var a: Int
def main():
    var l: List[P[ev(7)]] = []
    print(len(l))
" "failedEvaluation"

-- No output can be flushed at compile time.
#guard rejected "def f() -> Int:
    print(\"a\", flush=True)
    return 3
comptime N = f()
def main():
    print(N)
" "failedEvaluation"
#guard prints "def f(i: Int) -> Int:
    if i > 1:
        print(\"a\", flush=True)
    return 3
comptime N = f(1)
def main():
    print(N)
" ["3"]

end MojoGrimoireTest.Comptime.Unread
