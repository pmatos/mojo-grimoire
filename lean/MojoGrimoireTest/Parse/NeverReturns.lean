import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of `exit` and of other calls that never return (#1906). Each expected
outcome is the compiler's (the pinned nightly), as `tests/sweep/exit/` and
`tests/sweep/lifetimes/` record it.
-/

namespace MojoGrimoireTest.Parse.NeverReturns

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What the program `source` does; `none` when it is not read. -/
private def outcome (source : String) : Option Outcome :=
  match parseSubset ("from std.sys import exit\n" ++ source) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error of the checker for the program `source`. -/
private def rejection (source : String) : Option CheckError :=
  match outcome source with
  | some (.rejected r) => some r.error
  | _ => none

/-- A type that says when it dies, a borrow of it, and a call that never
returns. -/
private def counted : String := "
struct T(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print(\"del\", self.n)
def use(t: T):
    print(\"use\", t.n)
def take(var t: T):
    print(\"take\", t.n)
def may(c: Int) raises:
    if c == 1:
        raise Error(\"e\")
def quit(code: Int) -> Never:
    print(\"quit\")
    exit(code)
"

-- The code ends the program with its last eight bits, and 0 as a program that
-- finished.
#guard outcome "def main():\n    print(1)\n    exit()\n    print(2)" == some (.finished ["1"])
#guard outcome "def main():\n    print(1)\n    exit(code=256)" == some (.finished ["1"])
#guard outcome "def main():\n    exit(True)" == some (.failed (.exited 1) [])
#guard (outcome "def main():\n    exit(\"a\")") matches some (.rejected ⟨_, .noMatchingInit _⟩)

-- Neither a handler nor a `finally` sees it.
#guard outcome "def main():\n    try:\n        exit(3)\n    finally:\n        print(1)" == some (.failed (.exited 3) [])

-- A function that ends in such a call needs no `return`, and one that is
-- declared to never return has no end.
#guard outcome "def f(c: Int) -> Int:\n    if c > 0:\n        return 5\n    exit(2)\ndef main():\n    print(f(1))\n    print(f(0))"
  == some (.failed (.exited 2) ["5"])
#guard (rejection "def f() -> Never:\n    print(1)\ndef main():\n    f()") matches some (.missingReturn ..)
#guard (rejection "def main():\n    var x: Int = exit(1)\n    print(x)") matches some (.typeMismatch ..)

-- No variable dies at the call. One that is read last before a branch that may
-- end the program lives until after the test.
private def branch (c : Nat) : String := counted ++ s!"
def f(c: Int):
    var x = T(1)
    use(x)
    print(\"a\")
    if c == 1:
        quit(4)
    print(\"end\")
def main():
    f({c})"
#guard outcome (branch 0) == some (.finished ["use 1", "a", "del 1", "end"])
#guard outcome (branch 1) == some (.failed (.exited 4) ["use 1", "a", "quit"])

-- In a handler, the call keeps a variable up to the last statement that can
-- raise.
private def handler (c : Nat) : String := counted ++ s!"
def main():
    var x = T(1)
    use(x)
    try:
        may({c})
        print(\"t\")
    except:
        exit(0)
    print(\"end\")"
#guard outcome (handler 0) == some (.finished ["use 1", "del 1", "t", "end"])
#guard outcome (handler 1) == some (.finished ["use 1"])

-- A variable that some path moved is not used, so it dies as it does without
-- the call.
private def moved (c : Nat) : String := counted ++ s!"
def main():
    var x = T(1)
    var c = {c}
    if c == 1:
        take(x^)
    print(\"m\")
    exit(0)"
#guard outcome (moved 0) == some (.finished ["del 1", "m"])
#guard outcome (moved 1) == some (.finished ["take 1", "del 1", "m"])

-- A value with a part moved out cannot stay.
#guard (rejection (counted ++ "
struct P:
    var a: T
    var b: T
    def __init__(out self):
        self.a = T(1)
        self.b = T(2)
def main():
    var p = P()
    take(p.a^)
    exit(0)")) matches some (.partiallyDestroyed "p")

-- A value that the function was lent for writing stays too.
#guard outcome (counted ++ "
def f(mut t: T):
    print(\"in\")
    exit(1)
def main():
    var t = T(1)
    f(t)") == some (.failed (.exited 1) ["in"])

-- The fields of a half-built `self` die at their last use, which is `exit`
-- itself when it reads one of them.
private def half (code : String) : String := counted ++ s!"
struct P:
    var a: T
    var b: T
    def __init__(out self, c: Int):
        self.a = T(5)
        print(\"set\")
        if c == 1:
            print(\"y\")
            exit({code})
        self.b = T(6)
def main():
    var p = P(1)"
#guard outcome (half "self.a.n") == some (.failed (.exited 5) ["set", "y"])
#guard outcome (half "3") == some (.failed (.exited 3) ["set", "del 5", "y"])

-- A struct of the program may take the name of the type.
#guard outcome "struct Never:\n    def __init__(out self):\n        pass\ndef f() -> Never:\n    return Never()\ndef main():\n    _ = f()\n    print(1)"
  == some (.finished ["1"])

end MojoGrimoireTest.Parse.NeverReturns
