import MojoGrimoire.Driver.Main

/-!
Tests of the errors that a `try` counts by the text of its body, of leaving a function from
a handler that no error reaches, and of types with open parameters in handlers (#1918).
The rule is checked by the probes `rt_*`, `dr_*`, `ds_*`, `dt_*`, `im_*` and `oe_*` of
`tests/sweep/typed-errors/` and `bc_*` of `tests/sweep/open-types/`; this is a sample of
each part. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.ErrorsByText

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match joinFiles ⟨[(["main"], .file source)], ["main"]⟩ with
  | .error _ => .error "import"
  | .ok joined => match joined.parse with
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

/-! A branch of a `comptime if` that is not chosen gives a `try` its errors. -/

#guard rejected "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
@fieldwise_init
struct EB(Copyable, Writable):
    var s: String
def main():
    try:
        comptime if True:
            raise EA(1)
        else:
            raise EB(\"x\")
    except e:
        print(e.n)
" "unknownAttribute"

#guard rejected "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
@fieldwise_init
struct EB(Copyable, Writable):
    var s: String
def main():
    try:
        comptime if False:
            raise EB(\"x\")
        else:
            raise EA(1)
    except EA:
        print(\"a\")
" "unhandledError"

#guard prints "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
@fieldwise_init
struct EB(Copyable, Writable):
    var s: String
def g[n: Int]():
    try:
        comptime if n == 2:
            raise EB(\"x\")
        raise EA(1)
    except e:
        print(e)
def main():
    g[1]()
    g[2]()
" ["EA(n=1)", "EB(s=x)"]

#guard prints "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
@fieldwise_init
struct EB(Copyable, Writable):
    var s: String
def main():
    try:
        comptime if False:
            raise EB(\"x\")
        print(3)
    except e:
        print(e.s)
    print(4)
" ["3", "4"]

#guard prints "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
@fieldwise_init
struct EB(Copyable, Writable):
    var s: String
def main():
    try:
        comptime if False:
            try: raise EB(\"x\")
            except: pass
        raise EA(1)
    except e:
        print(e.n)
" ["1"]

/-! So does what a bound declares, whatever the type argument has. -/

#guard prints "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
trait R:
    def run(self) raises EA -> Int: ...
struct S(R):
    def __init__(out self): pass
    def run(self) -> Int: return 3
def go[T: R](t: T) -> Int:
    try:
        return t.run()
    except e:
        return e.n
def go2[T: R](t: T) raises EA -> Int: return t.run()
def go3[T: R](t: T) -> Int:
    try: return t.run()
    except EA: return 9
def main():
    print(go(S()), go3(S()))
    try: print(go2(S()))
    except e: print(e.n)
" ["3 3", "3"]

#guard prints "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
trait R:
    def make(self) raises EA -> Int: ...
    def more(self) -> Int: ...
@fieldwise_init
struct S(R, Copyable):
    var k: Int
    def make(self) -> Int: return self.k
    def more(self) -> Int: return 2
def go[T: R & Copyable & Deinitable](t: T) -> Int:
    try:
        var u = t.copy()
        if u.make() > 3: return u.make()
        while u.make() < 0: pass
        return t.more()
    except e:
        return e.n
def main(): print(go(S(1)), go(S(5)))
" ["2 5"]

#guard prints "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
@fieldwise_init
struct EB(Copyable, Writable):
    var n: Int
trait R:
    def make(self) raises EA -> Int: ...
struct S(R):
    def __init__(out self): pass
    def make(self) -> Int: return 3
def go[T: R](t: T) -> String:
    try:
        if t.make() == 3: raise EB(4)
        return \"none\"
    except e:
        return repr(e)
def main(): print(go(S()))
" ["Error('EB(n=4)')"]

#guard prints "struct M:
    def __init__(out self): pass
    def __enter__(self): pass
    def __exit__(self): print(\"exit\")
@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
trait R:
    def make(self) raises EA -> Int: ...
struct S(R):
    def __init__(out self): pass
    def make(self) -> Int: return 3
def go[T: R](t: T) -> Int:
    try:
        with M():
            return t.make()
    except e:
        return e.n
def main(): print(go(S()))
" ["exit", "3"]

/-! Leaving the function from a handler that no error reaches needs a value in each parameter that is
not in a register. -/

#guard prints "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
struct S:
    def __init__(out self): pass
def make() raises EA -> Int: raise EA(8)
def other() raises: raise Error(\"x\")
def typed() raises EA: raise EA(1)
def go(t: Int) -> Int:
    try:
        return make()
    except EA as e:
        return e.n
    except:
        return 0
def main():
    print(go(1))
" ["8"]

#guard rejected "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
struct S:
    def __init__(out self): pass
def make() raises EA -> Int: raise EA(8)
def other() raises: raise Error(\"x\")
def typed() raises EA: raise EA(1)
def go(t: String) -> Int:
    try:
        return make()
    except EA as e:
        return e.n
    except:
        return 0
def main():
    print(go(\"a\"))
" "uninitializedAtExit"

#guard prints "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
struct S:
    def __init__(out self): pass
def make() raises EA -> Int: raise EA(8)
def other() raises: raise Error(\"x\")
def typed() raises EA: raise EA(1)
def go(var t: S) -> Int:
    try:
        return make()
    except EA as e:
        return e.n
    except:
        return 0
def main():
    print(go(S()))
" ["8"]

#guard rejected "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
struct S:
    def __init__(out self): pass
def make() raises EA -> Int: raise EA(8)
def other() raises: raise Error(\"x\")
def typed() raises EA: raise EA(1)
def go(t: S) raises -> Int:
    try:
        return make()
    except EA as e:
        return e.n
    except:
        raise Error(\"x\")
def main() raises:
    print(go(S()))
" "uninitializedUse"

#guard rejected "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
struct S:
    def __init__(out self): pass
def make() raises EA -> Int: raise EA(8)
def other() raises: raise Error(\"x\")
def typed() raises EA: raise EA(1)
def go(ref t: S) raises -> Int:
    try:
        return make()
    except EA as e:
        return e.n
    except:
        other()
    return 1
def main() raises:
    var s = S()
    print(go(s))
" "uninitializedUse"

#guard prints "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
struct S:
    var v: Int
    def __init__(out self): self.v = 1
struct R(RegisterPassable):
    var v: Int
    def __init__(out self): self.v = 1
@fieldwise_init
struct T(TrivialRegisterPassable):
    var v: Int
@fieldwise_init
struct W(Copyable):
    var v: Int
def make() raises EA -> Int: raise EA(8)
def go(t: Span[Int, _]) -> Int:
    try:
        return make()
    except e:
        if e.n == 9: return 2
        return e.n
def go2(t: Span[Int, _]) -> Int:
    try:
        return make()
    except EA as e:
        return e.n
    except:
        return 0
def main():
    var l = [1, 2]
    print(go2(Span(l)), len(l))
" ["8 2"]

#guard rejected "@fieldwise_init
struct EA(Copyable, Writable):
    var n: Int
struct S:
    var v: Int
    def __init__(out self): self.v = 1
struct R(RegisterPassable):
    var v: Int
    def __init__(out self): self.v = 1
@fieldwise_init
struct T(TrivialRegisterPassable):
    var v: Int
@fieldwise_init
struct W(Copyable):
    var v: Int
def make() raises EA -> Int: raise EA(8)
def go(t: R) -> Int:
    try:
        return make()
    except e:
        if e.n == 9: return 2
        return e.n
def go2(t: R) -> Int:
    try:
        return make()
    except EA as e:
        return e.n
    except:
        return 0
def main():
    var l = [1, 2]
    print(go2(R()), len(l))
" "uninitializedAtExit"

/-! A library type after `except` that the file imports is a type, also under a new name. -/

#guard rejected "from std.collections import Deque
def main():
    try: raise Error(\"x\")
    except Deque: print(\"k\")
" "unhandledError"

#guard rejected "from std.collections.dict import DictKeyError as D
def main():
    try: raise Error(\"x\")
    except D: print(\"k\")
" "unhandledError"

#guard prints "from std.collections import Deque as D
def main():
    try: raise Error(\"x\")
    except Int: print(\"k\")
" ["k"]

#guard prints "from std.math import sqrt
def main():
    try: raise Error(\"x\")
    except sqrt: print(\"k\", sqrt)
" ["k x"]

/-! Types with parameters left open. -/

#guard rejected "def f() raises Some[Writable]: pass
def main(): print(1)
" "invalidType"

#guard rejected "def f() -> Some[Writable]: return 3
def main(): print(1)
" "invalidType"

#guard rejected "def main():
    var x: List[Some[Writable]] = []
    print(1)
" "typeMismatch"

#guard rejected "from std.collections.dict import DictKeyError
def main():
    print(DictKeyError(3))
" "noMatchingInit"

#guard rejected "from std.collections.dict import DictKeyError
def main():
    var d = {1: 2}
    try: print(d[3])
    except DictKeyError: print(\"k\")
" "unhandledError"

#guard rejected "from std.collections.dict import DictKeyError
def main():
    var d = {1: 2}
    try: print(d[3])
    except DictKeyError as e: print(\"k\")
" "invalidType"

#guard rejected "enum ER(Copyable, Writable):
    case bad
def f(k: Int) raises ER:
    if k == 1: raise .bad
def main() raises:
    try: f(1)
    except e: print(e)
    raise .worse
" "unknownAttribute"

#guard rejected "def main():
    var d: Dict[Int, Int] = Dict()
    print(1)
" "noMatchingInit"

#guard rejected "from std.collections import Counter
def main():
    var d = Counter()
    print(1)
" "noMatchingInit"

end MojoGrimoireTest.Parse.ErrorsByText
