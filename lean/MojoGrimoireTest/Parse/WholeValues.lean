import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
`make().part^`, a transfer of a field of a value that a call gives (#1594,
#1599): it borrows the field, and cannot take it. `make()^` is `make()`, but
moves the value into a variable. The programs are among those
of `tests/sweep/value-transfers/`.
-/

namespace MojoGrimoireTest.Parse.WholeValues

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `T` prints when it is destroyed, and `one()` gives a struct that holds one. -/
private def declarations : List String :=
  ["struct T(Movable):", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n", "        print(\"move\", self.n)",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "    def get(self) -> Int:", "        return self.n",
   "    def eat(var self) -> Int:", "        return self.n",
   "@fieldwise_init", "struct One(Movable):", "    var t: T", "    var k: Int",
   "def one() -> One:", "    return One(T(1), 5)",
   "def pair() -> Tuple[T, Int]:", "    return (T(1), 4)",
   "def rd(t: T):", "    print(\"rd\", t.n)",
   "def mu(mut t: T):", "    print(\"mu\", t.n)",
   "def va(var t: T):", "    print(\"va\", t.n)"]

/-- The outcome of `main` with the lines `body`, after the declarations. -/
private def outcome (body : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate (declarations ++ "def main():" :: body.map ("    " ++ ·)))).toOption.map (run · 100000)

/-- Whether `main` with the lines `body` would leave a temporary in part. -/
private def splits (body : List String) : Bool :=
  outcome body matches some (.rejected ⟨_, .partiallyDestroyed _⟩)

#guard outcome ["rd(one().t^)", "print(\"m\")"] == some (.finished ["move 1", "rd 1", "del 1", "m"])
#guard outcome ["print(one().t^.get())"] == some (.finished ["move 1", "del 1", "1"])
#guard outcome ["_ = one().t^", "print(\"m\")"] == some (.finished ["move 1", "del 1", "m"])
#guard outcome ["var k = one().k^", "print(k)"] == some (.finished ["move 1", "del 1", "5"])
#guard splits ["va(one().t^)"]
#guard splits ["print(one().t^.eat())"]
#guard splits ["var t = one().t^", "print(\"m\")"]
#guard splits ["var ts = [one().t^]", "print(len(ts))"]
#guard outcome ["mu(one().t^)"] matches some (.rejected ⟨_, .immutablePlace _⟩)
#guard outcome ["rd(pair()[0]^)"] matches some (.rejected ⟨_, .transferFromElement _⟩)

#guard outcome ["rd(T(3)^)", "print(\"m\")"] == some (.finished ["rd 3", "del 3", "m"])
#guard outcome ["var t = T(3)", "print(t.n)"] == some (.finished ["3", "del 3"])
#guard outcome ["var t = T(3)^", "print(t.n)"] == some (.finished ["move 3", "3", "del 3"])
#guard outcome ["var t = T(3)^^", "print(t.n)"] == some (.finished ["move 3", "3", "del 3"])

/-! `ref` to a subscript of a struct holds the value that its getter gives. -/

#guard ((parseSubset ("\n".intercalate
  ["struct G:", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __getitem__(self, i: Int) -> List[Int]:", "        return [i, self.n]",
   "def main():", "    var g = G(4)", "    ref a = g[3]", "    a[0] += 1", "    ref b = g[7]^", "    print(a[0], b[0], b[1])"])).toOption.map
  (run · 100000)) == some (.finished ["4 7 4"])

end MojoGrimoireTest.Parse.WholeValues
