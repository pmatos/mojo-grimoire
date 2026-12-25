import MojoGrimoire.Driver.Main

/-!
Tests of the errors of the body of a `with` whose manager has an `__exit__`
for them (#1821, #1918): the type that they are made in, and what a `try`
around the `with` sees. The rule is checked by the probes of
`tests/sweep/with/`; this is one test of each part of it. Each verdict is the
pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.WithErrors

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

/-- Two types of errors, a function that raises each, and a manager whose
`__exit__` takes errors of one of them. -/
private def structs : String := "@fieldwise_init
struct A(Copyable, Writable):
    var n: Int
@fieldwise_init
struct B(Copyable, Writable):
    var n: Int
def fa(k: Int) raises A:
    if k > 0:
        raise A(k)
def fb(k: Int) raises B:
    if k > 0:
        raise B(k)
struct G(Movable):
    var stop: Bool
    def __init__(out self, stop: Bool):
        self.stop = stop
    def __enter__(self):
        pass
    def __exit__(self):
        print(\"exit\")
    def __exit__(self, e: A) -> Bool:
        print(\"exit\", e.n)
        return self.stop
"

-- Each error of the body is made in the type that `__exit__` takes, and is
-- raised again in it.
#guard prints (structs ++ "def f(stop: Bool) raises A:
    with G(stop):
        fa(3)
    print(\"after\")
def main():
    for stop in [True, False]:
        try:
            f(stop)
        except e:
            print(\"got\", e.n)
")
  ["exit 3", "after", "exit 3", "got 3"]

-- One that does not convert to this type is a mismatch.
#guard rejected (structs ++ "def main() raises:
    with G(True):
        raise B(1)
") "typeMismatch"

-- The function must be able to raise that type.
#guard rejected (structs ++ "def f() raises B:
    with G(True):
        print(\"in\")
def main():
    pass
") "typeMismatch"

-- So in a `try` only the handler for this type can have an error, even if the
-- body raises none.
#guard rejected (structs ++ "def main():
    try:
        with G(True):
            print(\"in\")
    except A as e:
        print(\"A\", e)
    except e:
        print(e)
") "uninitializedUse"
#guard prints (structs ++ "def main():
    try:
        with G(True):
            print(\"in\")
    except e:
        print(\"A\", e)
")
  ["in", "exit"]

-- The body counts as one that raises at each of its ends.
#guard rejected (structs ++ "def f() -> Int:
    try:
        with G(True):
            return 1
    except:
        pass
def main():
    print(f())
") "missingReturn"
#guard rejected (structs ++ "def main():
    var z: Int
    try:
        with G(True):
            print(\"in\")
        z = 5
    except:
        pass
    print(z)
") "uninitializedUse"
#guard prints (structs ++ "def main():
    var z: Int
    try:
        with G(True):
            z = 5
    except:
        pass
    print(z)
")
  ["exit", "5"]

-- Neither holds where no error can be raised.
#guard prints (structs ++ "def f() -> Int:
    with G(True):
        return 1
def main():
    print(f())
")
  ["exit", "1"]

-- A function that cannot raise is told so, whatever `__exit__` takes.
#guard rejected (structs ++ "def main():
    with G(True):
        raise B(1)
") "raisingCall"

-- A `with` with no `__exit__` for errors makes the errors of its body one type, and a
-- `finally` does not.
#guard rejected (structs ++ "struct P(Movable):
    def __init__(out self):
        pass
    def __enter__(self):
        pass
    def __exit__(self):
        print(\"exit\")
def main():
    try:
        with P():
            fa(0)
            fb(1)
    except A as e:
        print(\"A\", e.n)
    except B as e:
        print(\"B\", e.n)
") "unhandledError"
#guard prints (structs ++ "def main():
    try:
        try:
            fa(0)
            fb(1)
        finally:
            print(\"finally\")
    except A as e:
        print(\"A\", e.n)
    except B as e:
        print(\"B\", e.n)
")
  ["finally", "B 1"]

-- A function needs a `return` where an error goes on past a cleanup, even if the
-- cleanup returns.
#guard rejected (structs ++ "def f() -> Int:
    try:
        try:
            fa(1)
            return 1
        finally:
            return 2
    except:
        pass
def main():
    print(f())
") "missingReturn"

-- What the handler reads lives until the plain `__exit__`, though nothing raises.
#guard prints (structs ++ "struct Loud(Movable, Writable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print(\"del\", self.n)
def main():
    var z = Loud(4)
    try:
        with G(True):
            print(\"in\")
    except:
        print(z)
")
  ["in", "del 4", "exit"]

end MojoGrimoireTest.Parse.WithErrors
