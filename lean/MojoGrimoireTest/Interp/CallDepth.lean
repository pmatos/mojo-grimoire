import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the bound on the depth of calls (#246). Each function body under
way, `main`'s, a call's, an `__init__`'s or a `__deinit__`'s, counts the
levels its syntax nests (`bodyDepth`), and a run whose bodies under way
count more levels than the bound stops with `outOfFuel`, after the lines it
printed, however much fuel is left. Only the bodies under way count, not
those that have ended. The tests give small bounds; the driver's is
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

/-- The levels that the function `f` of the program whose lines are `ls`
counts once elaborated (`bodyDepth`). -/
private def funDepth (ls : List String) (f : Name) : Nat :=
  ((programOf ls).bind fun p => findFun (elabProgram p) f).elim 0 (bodyDepth ·.body)

-- A body counts one level, plus the levels of syntax above its deepest
-- site: a `pass` holds none, `return x + 1` destroys what the body owns
-- one level down, and `return f(x) + 1` calls `f` three levels down.
#guard stmtSites .pass == 0
#guard stmtSites (.ret (some (.binary .add (.place (.var "x")) (.int 1)))) == 1
#guard stmtSites (.ret (some (.binary .add (.call "f" [.place (.var "x")]) (.int 1)))) == 3
#guard bodyDepth [.pass, .ifElse (.bool true) [.pass] []] == 1
#guard bodyDepth [] == 1

-- Syntax with no site below it counts nothing: a sum of 300 terms, or an
-- assignment of an `Int` at the end of a chain of `if`s.
#guard stmtSites (.decl "s" .int (some ((List.replicate 300 (Expr.place (.var "n"))).foldl
  (.binary .add) (.int 0)))) == 0
#guard stmtSites ((List.range 300).foldl (fun s _ => .ifElse (.bool true) [] [s])
  (.assign (.var "r") (.int 1))) == 0

-- Each argument of a call is evaluated one level deeper than the one
-- before it; the elements of a list are not.
#guard exprSites (.call "g" [.int 0]) == 1
#guard exprSites (.call "g" [.call "h" [], .int 0, .int 0]) == 2
#guard exprSites (.call "g" [.int 0, .int 0, .call "h" []]) == 4
#guard exprSites (.list .unknown [.int 0, .int 0, .call "h" []]) == 2

/-- `f(n)` prints `n` and recurses down to 0, so that the bodies of `main`
and of `f` nest `n + 2` deep, and then prints `n`. -/
private def down (n : Nat) : List String := [
  "def f(n: Int) -> Int:",
  "    print(n)",
  "    if n == 0:",
  "        return 0",
  "    return f(n - 1) + 1",
  "",
  "def main():",
  s!"    print(f({n}))"]

/-- The levels that `main` and `k` bodies of `f` of `down` count. -/
private def downDepth (k : Nat) : Nat :=
  funDepth (down 0) "main" + k * funDepth (down 0) "f"

-- `main`, `f(3)`, `f(2)`, `f(1)` and `f(0)` nest five bodies deep.
#guard runWith (downDepth 4) (down 3) == some (.finished ["3", "2", "1", "0", "3"])
#guard runWith (downDepth 4 - 1) (down 3) == some (.failed .outOfFuel ["3", "2", "1"])
#guard runWith (downDepth 0) (down 3) == some (.failed .outOfFuel [])
#guard runWith 0 (down 3) == some (.failed .outOfFuel [])

-- A call nested deeper in its body counts more levels.
#guard funDepth (down 0) "f" < funDepth (down 0 |>.set 4 "    return ((f(n - 1) + 1) + 1) - 1") "f"

/-- Fifty calls of `g`, one after the other. -/
private def fifty : List String := [
  "def g(k: Int) -> Int:",
  "    if k > 100:",
  "        return 0",
  "    return 1",
  "",
  "def main():",
  "    var s = 0",
  "    var i = 0",
  "    while i < 50:",
  "        s += g(i)",
  "        i += 1",
  "    print(s)"]

-- Calls made one after the other do not add up: only one `g` is under way
-- at a time.
#guard runWith (funDepth fifty "main" + funDepth fifty "g") fifty == some (.finished ["50"])
#guard runWith (funDepth fifty "main" + funDepth fifty "g" - 1) fifty ==
  some (.failed .outOfFuel [])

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

/-- The levels of `main`, `__init__` and `__deinit__` of `lifetime`. -/
private def lifetimeDepths : Nat × Nat × Nat :=
  match (programOf lifetime).map elabProgram with
  | some p => match findStruct p "D" with
    | some sd => (funDepth lifetime "main", (sd.init.map (bodyDepth ·.body)).getD 0,
        (sd.deinit.map bodyDepth).getD 0)
    | none => (0, 0, 0)
  | none => (0, 0, 0)

-- `__init__` and `__deinit__` each run as a body of their own, inside
-- `main`'s, one after the other; destroying the struct takes one more
-- level, inside which its `__deinit__` runs.
#guard let (m, i, d) := lifetimeDepths
  0 < i && 0 < d && runWith (m + max i (d + 1)) lifetime ==
    some (.finished ["init 1", "use 1", "deinit 1"])
#guard let (m, i, _) := lifetimeDepths
  runWith (m + i - 1) lifetime == some (.failed .outOfFuel [])
#guard let (m, i, d) := lifetimeDepths
  !(i < d + 1) || runWith (m + d) lifetime == some (.failed .outOfFuel ["init 1", "use 1"])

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
