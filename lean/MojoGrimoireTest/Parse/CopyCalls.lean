import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Values made by the keywords `copy` and `move`, and the keywords of the operators of
numbers (#1594, #1740). The programs are among those of `tests/sweep/keywords/`,
whose names start with `lk_`.
-/

namespace MojoGrimoireTest.Parse.CopyCalls

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `T` prints when it is copied, moved and destroyed. -/
private def declarations : List String :=
  ["struct T(Copyable):", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        self.n = copy.n", "        print(\"copy\", self.n)",
   "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n", "        print(\"move\", self.n)",
   "def say(n: Int) -> Int:", "    print(\"say\", n)", "    return n",
   "struct D(Copyable):", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 100", "        print(\"copy\", copy.n)",
   "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n", "        print(\"move\", self.n)",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "def see(d: D):", "    print(\"see\", d.n)",
   "def own(var d: D):", "    print(\"own\", d.n)"]

/-- The outcome of `main` with the lines `body`, after the declarations. -/
private def outcome (body : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate (declarations ++ "def main():" :: body.map ("    " ++ ·)))).toOption.map (run · 100000)

#guard outcome ["var n = 4", "print(Int(copy=n) + Int(move=5))"] == some (.finished ["9"])
#guard outcome ["var xs: List[Int] = [1, 2]", "var ys = List(copy=xs)", "ys.append(3)", "print(len(xs), len(ys))"] ==
  some (.finished ["2 3"])
#guard outcome ["var t = T(1)", "var u = T(copy=t)", "print(t.n + u.n)"] == some (.finished ["copy 1", "2"])
-- A value that no variable holds moves once more, also where only a member of it is read.
#guard outcome ["var u = T(move=T(1))", "print(u.n)"] == some (.finished ["move 1", "1"])
#guard outcome ["print(T(copy=T(1)).n)"] == some (.finished ["move 1", "1"])
-- The last use of `d` moves it, as the last use of any variable does, and an earlier one copies it.
#guard outcome ["var d = D(1)", "var e = D(copy=d)", "print(e.n)"] == some (.finished ["move 1", "1", "del 1"])
#guard outcome ["var d = D(1)", "var e = D(copy=d)", "print(e.n, d.n)"] ==
  some (.finished ["copy 1", "101 1", "del 101", "del 1"])
-- An argument of a function takes the value itself: only the copy that `d` needs is seen.
#guard outcome ["var d = D(1)", "see(D(copy=d))", "own(D(copy=d))"] ==
  some (.finished ["copy 1", "see 101", "del 101", "own 1", "del 1"])
-- `T(copy=d^)` only reads `d`, which may be used again.
#guard outcome ["var d = D(1)", "var e = D(copy=d^)", "print(e.n, d.n)"] ==
  some (.finished ["copy 1", "101 1", "del 101", "del 1"])
-- What nothing reads is not made.
#guard outcome ["var d = D(1)", "var e = D(copy=d)", "print(\"m\")"] == some (.finished ["del 1", "m"])
-- The arguments run in the order of the text.
#guard outcome ["var xs: List[Int] = [7]", "xs.resize(fill=say(5), length=say(2))", "print(xs[1])"] ==
  some (.finished ["say 5", "say 2", "5"])
#guard outcome ["var n = 7", "print(n.__pow__(exp=2), n.__rsub__(value=9))"] == some (.finished ["49 2"])

end MojoGrimoireTest.Parse.CopyCalls
