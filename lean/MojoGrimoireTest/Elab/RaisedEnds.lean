import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Interp.Run
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Parse.Subset

/-!
What dies as the last call that may raise returns (#1593, rules 1 and 7 of
`tests/sweep/raised-ends/README.md`). Each result is the pinned compiler's.
-/

namespace MojoGrimoireTest.Elab.RaisedEnds

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse

private def decls : List String := ["struct T(Movable):", "    var n: Int",
  "    def __init__(out self, n: Int):", "        self.n = n",
  "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n", "        print(\"move\", self.n)",
  "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
  "def give(n: Int) raises -> T:", "    if n < 0:", "        raise Error(\"give\")", "    return T(n)",
  "def last(n: Int) -> Int:", "    print(\"last\")", "    return n"]

private def inMain (ls : List String) : Option Outcome :=
  (parse ("\n".intercalate (decls ++ "def main():" :: ls))).toOption.map (run · 100000)

private def prints (ls out : List String) : Bool := inMain ls == some (.finished out)

/-- Whether the program `ls` is accepted, and once more after its elaboration. -/
private def rechecks (ls : List String) : Option Bool := do
  let prog ← (parseSubset ("\n".intercalate ls)).toOption
  let ir ← (checkSource (← SourceProgram.ofCore? prog)).toOption
  pure (checkElaborated ir).isOk

-- What only the handler needs dies as `give` returns, before the operands that follow.
#guard prints ["    var v = T(1)", "    try:", "        print(give(7).n, last(3))",
    "    except:", "        print(\"handler\", v.n)"]
  ["del 1", "last", "7 3", "del 7"]

-- The old value dies in its variable's place, before the store.
#guard prints ["    var v = T(1)", "    var t = T(2)", "    var w = T(3)",
    "    try:", "        t = give(7)", "        print(\"got\", t.n)",
    "    except:", "        print(\"handler\", v.n, t.n, w.n)"]
  ["del 3", "del 2", "del 1", "move 7", "got 7", "del 7"]

-- When the last call that may raise is not evaluated, the values die after the whole condition.
#guard prints ["    var v = T(1)", "    try:", "        print(last(3) == 4 and give(7).n == 7)",
    "    except:", "        print(\"handler\", v.n)"]
  ["last", "del 1", "False"]

-- When the call raises, they stay for the handler.
#guard prints ["    var v = T(1)", "    try:", "        print(give(-1).n, last(3))",
    "    except:", "        print(\"handler\", v.n)"]
  ["handler 1", "del 1"]

private def mixes (value : String) (out : List String) : Bool :=
  (parseSubset ("\n".intercalate (decls ++ ["comptime K: Int = 4", "struct P(Movable):", "    var a: T", "    var b: T",
      "    def __init__(out self):", "        self.a = T(1)", "        self.b = T(2)",
      "def count(n: Int) raises -> Int:", "    return n",
      "def mix(t: T, k: Int, i: Int) -> T:", "    print(\"mix\", t.n, k, i)", "    return T(k + i)",
      "def main() raises:", "    var p = P()", "    p.a = " ++ value, "    print(p.a.n, p.b.n)"]))).toOption.map (run · 100000)
    == some (.finished out)

-- A call that cannot raise, with a constant that it reads last: the old value dies before it runs, once.
#guard mixes "mix(p.b, K, count(3))" ["del 1", "mix 2 4 3", "7 2", "del 7", "del 2"]
#guard mixes "mix(p.b, 4, count(3))" ["del 1", "mix 2 4 3", "7 2", "del 7", "del 2"]
#guard mixes "mix(p.a, K, count(3))" ["mix 1 4 3", "del 1", "move 7", "7 2", "del 7", "del 2"]

-- A handler whose error stays, since a call there never returns, is accepted once more after its elaboration.
#guard (rechecks ["from std.os import abort", "@fieldwise_init", "struct E(Copyable):", "    var n: Int",
  "def give(n: Int) raises E -> Int:", "    if n < 0:", "        raise E(1)", "    return n",
  "def main():", "    try:", "        print(give(2))", "    except e:", "        abort()"]) == some true

end MojoGrimoireTest.Elab.RaisedEnds
