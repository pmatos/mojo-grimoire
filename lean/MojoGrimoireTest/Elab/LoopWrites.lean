import MojoGrimoire.Interp.Run
import MojoGrimoire.Parse.Infer

/-!
When a field dies that a `while True` or a `match` assigns on every way out (#1593, rule 10 of
`tests/sweep/assigned-values/README.md`), and what the arguments of a call made when a later one
raises (rule 9 of `tests/sweep/raised-ends/README.md`). Each result is the pinned compiler's.
-/

namespace MojoGrimoireTest.Elab.LoopWrites

open MojoGrimoire.Interp MojoGrimoire.Parse

private def decls : List String := ["struct T(Movable):", "    var n: Int",
  "    def __init__(out self, n: Int):", "        print(\"new\", n)", "        self.n = n",
  "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
  "struct P(Movable):", "    var a: T", "    var b: T",
  "    def __init__(out self):", "        self.a = T(1)", "        self.b = T(2)",
  "def raises_big(n: Int) raises -> Int:", "    if n > 0:", "        raise Error(\"big\")", "    return n",
  "def same(ref t: T) -> ref[t] T:", "    return t",
  "def three(a: T, b: T, n: Int):", "    print(n)"]

private def prints (ls out : List String) : Bool :=
  (parse ("\n".intercalate (decls ++ "def main() raises:" :: ls))).toOption.map (run · 100000) == some (.finished out)

-- The body of a `while True` assigns the field before the loop is left, so the old value dies before the loop.
#guard prints ["    var p = P()", "    while True:", "        print(\"in\")", "        p.b = T(3)", "        break",
    "    print(p.a.n)"]
  ["new 1", "new 2", "del 2", "in", "new 3", "1", "del 1", "del 3"]

-- A `break` before the assignment keeps the old value.
#guard prints ["    var p = P()", "    while True:", "        print(\"in\")", "        if p.a.n == 1:", "            break",
    "        p.b = T(3)", "    print(p.a.n)"]
  ["new 1", "new 2", "in", "1", "del 1", "del 2"]

-- Every case of a `match` assigns it.
#guard prints ["    var p = P()", "    match 5:", "    case 1:", "        p.b = T(3)", "    case _:", "        print(\"in\")",
    "        p.b = T(4)", "    print(p.a.n)"]
  ["new 1", "new 2", "del 2", "in", "new 4", "1", "del 1", "del 4"]

-- What the arguments made dies, the last made first, whether a parameter holds it or a call read it.
#guard prints ["    try:", "        three(T(1), same(T(2)), raises_big(3))", "    except e:", "        print(e)"]
  ["new 1", "new 2", "del 2", "del 1", "big"]
#guard prints ["    try:", "        print(T(1).n, same(T(2)).n, raises_big(3))", "    except e:", "        print(e)"]
  ["new 1", "new 2", "del 2", "del 1", "big"]

end MojoGrimoireTest.Elab.LoopWrites
