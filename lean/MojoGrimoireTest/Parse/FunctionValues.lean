import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of a function of the program used as a value, outside the subset
(#409): any use of its name but a call of it ends with exit 3, at the line
where its statement starts, by the ruling of 2026-11-30 on #197. A
variable or a parameter of its name hides it, for the rest of its block,
and a call, a field or a method of its name are unaffected. The target of
an assignment, `f = 5` or `f += 1`, is `immutablePlace` instead (#431).
Each verdict is the pinned compiler's, probed on the nightly
1.3.0.dev2026111905.
-/

namespace MojoGrimoireTest.Parse.FunctionValues

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- Whether the program whose lines are `ls` is outside the subset as the
construct `m`, at the line `n`. -/
private def outside (ls : List String) (n : Nat) (m : String) : Bool :=
  match readLines ls with
  | .error e => e == .outside ⟨n, m⟩
  | .ok _ => false

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match readLines ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The function `f`, on lines 1 and 2, and the struct `P`, on lines 3 to
6, then `main`, on line 7, whose body is `body`, from line 8. -/
private def inMain (body : List String) : List String :=
  ["def f() -> Int:", "    return 1",
   "struct P:", "    var v: Int", "    def __init__(out self, v: Int):", "        self.v = v",
   "def main():"] ++ body.map ("    " ++ ·)

private def fValue : String := outsideFunValue "f"

-- The function as a value: declared, printed, in a list, compared, in an
-- operation, a condition or an index, passed, discarded, transferred,
-- bound with `ref`, assigned to, or with a field or a method.
#guard outside (inMain ["var x = f", "print(x())"]) 8 fValue
#guard outside (inMain ["var x: Int = f"]) 8 fValue
#guard outside (inMain ["print(f)"]) 8 fValue
#guard outside (inMain ["_ = print(f)"]) 8 fValue
#guard outside (inMain ["var xs = [f, f]"]) 8 fValue
#guard outside (inMain ["print(f == f)"]) 8 fValue
#guard outside (inMain ["print(f + 1)"]) 8 fValue
#guard outside (inMain ["print(not f)"]) 8 fValue
#guard outside (inMain ["if f:", "    print(1)"]) 8 fValue
#guard outside (inMain ["while f:", "    print(1)"]) 8 fValue
#guard outside (inMain ["var xs: List[Int] = [1]", "print(xs[f])"]) 9 fValue
#guard outside (inMain ["print(len(f))"]) 8 fValue
#guard outside (inMain ["var p = P(f)"]) 8 fValue
#guard outside (inMain ["var xs = List[Int](f)"]) 8 fValue
#guard outside (inMain ["_ = f"]) 8 fValue
#guard outside (inMain ["f"]) 8 fValue
#guard outside (inMain ["var x = f^"]) 8 fValue
#guard outside (inMain ["ref r = f"]) 8 fValue
#guard outside (inMain ["var y = 1", "y = f"]) 9 fValue
#guard outside (inMain ["f[0] = 1"]) 8 fValue
#guard outside (inMain ["f[0][1] = 1"]) 8 fValue
#guard outside (inMain ["print(f.x)"]) 8 fValue
#guard outside (inMain ["f.x = 1"]) 8 fValue
#guard outside (inMain ["print(f.copy())"]) 8 fValue
#guard outside (inMain ["print(f[0])"]) 8 fValue
#guard outside (inMain ["var x = main"]) 8 (outsideFunValue "main")
-- Passed to a function, returned, and in a method.
#guard outside ["def f() -> Int:", "    return 1", "def g(k: Int) -> Int:", "    return k",
  "def main():", "    print(g(f))"] 6 fValue
#guard outside ["def f() -> Int:", "    return 1", "def g() -> Int:", "    return f",
  "def main():", "    print(g())"] 4 fValue
#guard outside ["def f() -> Int:", "    return 1", "struct P:", "    var v: Int",
  "    def __init__(out self):", "        self.v = 0", "    def m(self) -> Int:",
  "        return f", "def main():", "    print(1)"] 8 fValue
-- Before a variable of its name, and after the block of one.
#guard outside (inMain ["print(f)", "var f = 3"]) 8 fValue
#guard outside (inMain ["if True:", "    var f = 3", "    print(f)", "print(f)"]) 11 fValue
-- Whatever other error the program has, before it or after it.
#guard outside (inMain ["print(y)", "print(f)"]) 9 fValue

-- A call of the function, and a variable, a parameter or a field of its
-- name, are unaffected.
#guard runLines (inMain ["print(f())"]) == some (.finished ["1"])
#guard runLines (inMain ["var f = 3", "print(f)"]) == some (.finished ["3"])
#guard runLines (inMain ["var y = 3", "ref f = y", "print(f)"]) == some (.finished ["3"])
#guard runLines (inMain ["if True:", "    var f = 3", "    print(f)", "print(f())"]) ==
  some (.finished ["3", "1"])
#guard runLines ["def f() -> Int:", "    return 1", "def g(f: Int) -> Int:", "    return f",
  "def main():", "    print(g(4))"] == some (.finished ["4"])
#guard runLines ["def f() -> Int:", "    return 1", "struct P:", "    var f: Int",
  "    def __init__(out self, f: Int):", "        self.f = f",
  "    def get(self) -> Int:", "        return self.f",
  "def main():", "    var p = P(2)", "    print(p.f, p.get(), f())"] ==
  some (.finished ["2 2 1"])
-- Names that are no function of the program keep the checker's error: a
-- standard-library function, a struct and a method.
#guard runLines (inMain ["var x = len"]) == some (.rejected ⟨"main", .unknownVariable "len"⟩)
#guard runLines (inMain ["var x = P"]) == some (.rejected ⟨"main", .unknownVariable "P"⟩)

end MojoGrimoireTest.Parse.FunctionValues
