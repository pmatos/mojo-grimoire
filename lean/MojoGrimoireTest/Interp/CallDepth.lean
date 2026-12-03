import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the bound on the depth of calls (#246). Each step of evaluation
under way takes its levels (`nested`), and a run whose steps under way
would take more levels than the bound stops with `outOfFuel`, after the
lines it printed, however much fuel is left. Only the steps under way
count, not those that have ended. The tests give small bounds; the driver's is
`maxDepth`.
-/

namespace MojoGrimoireTest.Interp.CallDepth

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse
open MojoGrimoire.Interp

/-- The program whose lines are `ls`, once parsed, if it is in the subset. -/
private def programOf (ls : List String) : Option Program :=
  (parseSubset ("\n".intercalate ls)).toOption

/-- Runs the program whose lines are `ls` with plenty of fuel, its bodies
nested at most `depth` levels deep. -/
private def runWith (depth : Nat) (ls : List String) : Option Outcome :=
  (programOf ls).map (run · 100000 depth)

-- Entering the next argument spends fuel even after the preceding argument has returned.
#guard (programOf [
  "def mark(x: Int) -> Int:",
  "    print(x)",
  "    return x",
  "",
  "def take(var a: Int, var b: Int, var c: Int) -> Int:",
  "    return a + b + c",
  "",
  "def main():",
  "    print(take(mark(1), mark(2), mark(3)))"]).map (run · 18 maxDepth) ==
  some (.failed .outOfFuel ["1", "2"])

-- The first while test receives the fuel left by its enclosing statement.
#guard (programOf [
  "def main():",
  "    var i = 0",
  "    while i < 2:",
  "        print(i)",
  "        i += 1"]).map (run · 13 maxDepth) ==
  some (.finished ["0", "1"])

/-- The fewest levels at which the program whose lines are `ls` finishes,
if it does with at most 400. -/
private def least (ls : List String) : Option Nat :=
  (List.range 401).find? fun d => runWith d ls matches some (.finished _)

/-- `f(n)` recurses down to 0 after the statements `pre`, its call written
as `call`, and then prints `n`. -/
private def down (n : Nat) (pre : List String := []) (call := "f(n - 1) + 1") :
    List String := [
  "def g(n: Int) -> Int:",
  "    return 1",
  "",
  "def h(a: Int, b: Int, c: Int, d: Int) -> Int:",
  "    return a + b + c + d",
  "",
  "def f(n: Int) -> Int:",
  "    if n == 0:",
  "        return 0"] ++ pre.map ("    " ++ ·) ++ [
  s!"    return {call}",
  "",
  "def main():",
  s!"    print(f({n}))"]

/-- The levels that each call of `f` of `down` takes, from the fewest at
which `f(4)` and `f(8)` finish. -/
private def perCall (pre : List String := []) (call := "f(n - 1) + 1") : Option Nat := do
  let a ← least (down 4 pre call)
  let b ← least (down 8 pre call)
  pure ((b - a) / 4)

-- Each call under way takes the same levels, and a run that would take
-- more stops with `outOfFuel` after the lines it printed, with fuel to
-- spare. `main` and the calls `f(3)` down to `f(0)` are under way at once.
#guard (least (down 4)).bind (fun b => (least (down 3)).bind fun a =>
  (least (down 5)).map fun c => b - a == c - b && 0 < b - a) == some true
#guard (least (down 3)).map (fun d => runWith (d - 1) (down 3)) ==
  some (some (.failed .outOfFuel []))
#guard runWith 0 (down 3) == some (.failed .outOfFuel [])

-- Only the steps under way count. A deep `elif` chain, or a call deep in
-- a sum or in `if`s, that ends before the recursive call adds nothing to
-- each call; nor does a call deep in the same expression, evaluated
-- before it.
private def elifs : List String := ("if n == -1:" :: "    return 1" ::
  (List.range 30).flatMap fun k => [s!"elif n == -{k + 2}:", s!"    return {k + 2}"])
#guard perCall elifs == perCall []
#guard perCall ["var s = g(n)" ++ String.join (List.replicate 30 " + 1")] == perCall []
#guard perCall ("var x = 0" :: (List.range 30).map (fun k =>
  "".pushn ' ' (4 * k) ++ s!"if n > {k} - 1000:") ++
  ["".pushn ' ' 120 ++ "x = g(1)"]) == perCall []
#guard perCall [] == perCall (call := "g(n)" ++ String.join (List.replicate 30 " + 1") ++
  " - 30 + f(n - 1)")

-- A call nested deeper in its statement takes more levels; one in an
-- argument after others takes no more than one in the first, since the
-- arguments are evaluated one after the other.
#guard (perCall []).bind (fun a =>
  (perCall (call := "((f(n - 1) + 1) + 1) - 1")).map (decide <| a < ·)) == some true
#guard perCall (call := "h(f(n - 1), 1, 1, 1)") == perCall (call := "h(1, 1, 1, f(n - 1))")

/-- The extra active levels for two more calls nested inside an integer
argument. Both conventions receive the value returned by the inner call. -/
private def argumentLevels (conv : String) : Option Nat := do
  let body (n : Nat) := [
    "def g(" ++ conv ++ "x: Int) -> Int:", "    return x",
    "def f(n: Int) -> Int:", "    if n == 0:", "        return 0",
    "    return g(g(f(n - 1)))", "def main():", s!"    print(f({n}))"]
  let a ← least (body 2)
  let b ← least (body 4)
  return b - a

-- Delaying the copy requires no additional active frame for each call.
#guard (argumentLevels "").isSome && argumentLevels "var " == argumentLevels ""

/-- `g` called `k` times, one call after the other, each returning from
inside `if`s. -/
private def calls (k : Nat) : List String := [
  "def g(k: Int) -> Int:",
  "    if k >= 0:",
  "        if k > 100000:",
  "            return 0",
  "        return 1",
  "    return 2",
  "",
  "def main():",
  "    var s = 0",
  "    var i = 0",
  s!"    while i < {k}:",
  "        s += g(i)",
  "        i += 1",
  "    print(s)"]

-- Calls made one after the other do not add up, nor do the iterations of
-- a loop, nor the levels of the steps a `return` leaves.
#guard least (calls 1000) == least (calls 1)
#guard (least (calls 1)).isSome

/-- A struct whose `__init__` and `__deinit__` each print, and a `main`
that builds one. -/
private def lifetime : List String := [
  "struct D(Movable):",
  "    var k: Int",
  "",
  "    def __init__(out self, k: Int):",
  "        print(\"init\", k)",
  "        self.k = k",
  "",
  "    def __deinit__(deinit self):",
  "        print(\"deinit\", self.k)",
  "",
  "def main():",
  "    var d = D(1)",
  "    print(\"use\", d.k)"]

-- `__init__` and `__deinit__` each run inside `main`, one after the other;
-- below the levels that the run takes, it stops where the steps under way
-- would take more.
#guard (least lifetime).map (fun d => runWith (d - 1) lifetime != runWith d lifetime) ==
  some true
#guard (least lifetime).map (runWith · lifetime) ==
  some (some (.finished ["init 1", "use 1", "deinit 1"]))

-- A recursion that never ends, through an `__init__` that builds its own
-- struct, stops with `outOfFuel` at the bound, with fuel to spare.
#guard runWith 500 [
  "struct R(Movable):",
  "    var x: Int",
  "",
  "    def __init__(out self, n: Int):",
  "        var c = R(n + 1)",
  "        self.x = c.x + 1",
  "",
  "def main():",
  "    var r = R(0)",
  "    print(r.x)"] == some (.failed .outOfFuel [])

end MojoGrimoireTest.Interp.CallDepth
