import MojoGrimoire.Parse.Subset
import MojoGrimoire.Check.Env

/-!
The indices of an augmented assignment, evaluated once (#1134, #1538).
The suite runs many such programs with the compiler
(`tests/conformance/order/augmented_*`). The guards here check what is
saved, which no program shows.
-/

namespace MojoGrimoireTest.Parse.WriteTargets

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

private def lines (body : List String) : List String :=
  ["struct C(Copyable):", "    var n: Int", "    def __init__(out self):", "        self.n = 0",
    "    def __getitem__(self, i: Int) -> Int:", "        return self.n",
    "struct R(Copyable):", "    var c: C", "    def __init__(out self):", "        self.c = C()",
    "    def __getitem__(ref self, i: Int) -> ref [self] Int:", "        return self.c.n",
    "def same(ref c: C) -> ref [c] C:", "    return c",
    "def num(ref c: C) -> ref [c] Int:", "    return c.n",
    "def idx(i: Int) -> Int:", "    return i", "def main():", "    var i = 0",
    "    var xs: List[Int] = [1, 2]", "    var ys: List[List[Int]] = [[1], [2]]"] ++
    body.map ("    " ++ ·)

/-- The statements of `main` after its declarations. -/
private def written (body : List String) : Option (List Stmt) :=
  match parse ("\n".intercalate (lines body)) with
  | .ok prog => (findFun prog "main").map (·.body.drop 3)
  | .error _ => none

private def names (body : List String) : Option (List Name) :=
  (written body).map (·.filterMap fun
    | .decl x .. | .refDecl x _ => some x
    | _ => none)

-- An index that runs no call is not saved.
#guard names ["xs[0] += 1", "xs[i] += idx(1)", "xs[i + 1] -= 1", "ys[i][i] *= 2"] == some []
-- Each index of a target with a call is saved, but a constant one is not,
-- and the element before it is bound.
#guard names ["xs[idx(1)] += 1"] == some ["$index3_0"]
#guard names ["ys[i][idx(0)] += 1"] == some ["$index3_0", "$at3_1", "$index3_1"]
#guard names ["ys[1][idx(0)] += 1"] == some ["$at3_0", "$index3_0"]
-- A place that the write to an `Int` reads late stays, but a call in it is
-- saved, and so is the reference that a call returns.
#guard names ["i[xs[0]] += idx(1)"] == some []
#guard names ["i[xs[idx(0)]] += 1"] == some ["$index3_0_0"]
#guard (names ["var c = C()", "i[same(c).n] += 1"]).map (·.length) == some 2
-- So is the reference that the index itself returns, in a literal too.
#guard names ["var c = C()", "i[num(c)] += 1"] == some ["c", "$index4_0"]
#guard names ["var c = C()", "i[[num(c)]] += 1"] == some ["c", "$index4_0"]
#guard (written ["var c = C()", "i[num(c)] += 1"]).any (·.any (· matches .refDecl "$index4_0" _))
-- An index inside such a place is read before the value.
#guard names ["var c = C()", "i[xs[i]][idx(0)] += 1"] == some ["c", "$index4_0_0", "$index4_1"]
-- The element of a list that such an index subscripts is bound first.
#guard names ["xs[0][xs[idx(0)]] += 1"] == some ["$at3_0", "$index3_0_0"]
-- An element of an `Int` has no reference, so the one that holds it is bound.
#guard names ["xs[0][0][idx(0)] += 1"] == some ["$at3_0", "$index3_0"]
#guard names ["ys[0][0][0][idx(0)] += 1"] == some ["$at3_0", "$index3_0"]
#guard names ["i[0][0][idx(0)] += 1"] == some ["$index3_0"]
-- A subscript of a struct is a call: the reference that its getter returns
-- is saved as one, and so is a value.
#guard names ["var r = R()", "i[r[0]] += 1"] == some ["r", "$got4$i"]
#guard (written ["var r = R()", "i[r[0]] += 1"]).any (·.any (· matches .refDecl "$got4$i" _))
#guard names ["var c = C()", "i[c[0]] += 1"] == some ["c", "$index4_0"]
-- Two targets in one block have different names.
#guard names ["xs[idx(1)] += 1", "xs[idx(0)] += 1"] == some ["$index3_0", "$index4_0"]
-- A target with an error stays, for the check to report it.
#guard names ["xs[idx(1) == 1] += 1", "zs[idx(1)] += 1", "i.a[idx(1)] += 1"] == some []
-- The written-out form evaluates its index twice.
#guard names ["xs[idx(1)] = xs[idx(1)] + 1"] == some []

end MojoGrimoireTest.Parse.WriteTargets
