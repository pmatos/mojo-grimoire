import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of `q[i] = v` whose index differs from the getter's parameter only in
the names of nested function types (#1398): that mismatch waits until the
setter's call, after the value, but a mismatch inside a call in the index
is reported when the index is typed, before the value. The elements of a
literal index, and the index of a subscript with a setter, wait too.
-/

namespace MojoGrimoireTest.Check.SetterIndexRename

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- `FN` names a function that takes a function. `apply`'s type differs
from `FN` only in the name of its nested parameter. -/
private def header : List String :=
  ["def apply(f: def(x: Int) thin -> Int) -> Int:", "    return f(1)", "",
   "def max2(a: Int, b: Int) -> Int:", "    return a", "",
   "def pick(g: def(def(Int) thin -> Int) thin -> Int)" ++
     " -> def(def(Int) thin -> Int) thin -> Int:",
   "    return g", "",
   "struct R(Movable):", "    var v: Int",
   "    def __init__(out self):", "        self.v = 1",
   "    def __getitem__(self, g: def(def(Int) thin -> Int) thin -> Int) ->" ++
     " def(def(Int) thin -> Int) thin -> Int:",
   "        return g",
   "    def __setitem__(mut self, g: def(def(Int) thin -> Int) thin -> Int," ++
     " v: def(def(Int) thin -> Int) thin -> Int):",
   "        self.v = 2", "",
   "struct L(Movable):", "    var v: Int",
   "    def __init__(out self):", "        self.v = 1",
   "    def __getitem__(self, g: List[def(def(Int) thin -> Int) thin -> Int]) ->" ++
     " Int:",
   "        return self.v",
   "    def __setitem__(mut self, g: List[def(def(Int) thin -> Int) thin -> Int]," ++
     " v: Int):",
   "        self.v = v", "",
   "struct Q(Movable):", "    var v: Int",
   "    def __init__(out self):", "        self.v = 1",
   "    def __getitem__(self, g: def(def(Int) thin -> Int) thin -> Int) -> Int:",
   "        return self.v",
   "    def __setitem__(mut self, g: def(def(Int) thin -> Int) thin -> Int, v: Int):",
   "        self.v = v", "",
   "def t(g: def(def(Int) thin -> Int) thin -> Int):",
   "    var h = apply", "    var q = Q()", "    var r = R()", "    var l = L()"]

/-- The class of the error that rejects `t`, once `stmt` ends it. -/
private def outcome (stmt : String) : Option Outcome :=
  match parse ("\n".intercalate (header ++ ["    " ++ stmt, "", "def main():", "    print(1)"])) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def mismatch (stmt : String) : Bool :=
  outcome stmt matches some (.rejected ⟨"t", .typeMismatch _ _⟩)

-- Inside a call in the index, the mismatch comes before the value's errors.
#guard mismatch "q[pick(h)] = zz"
#guard mismatch "q[pick(h)] = q.nope"
-- With the index's own names matching, the value's error comes first.
#guard outcome "q[pick(g)] = zz" matches some (.rejected ⟨"t", .unknownVariable _⟩)
-- The index itself renamed: the value's error still comes first.
#guard outcome "q[h] = zz" matches some (.rejected ⟨"t", .unknownVariable _⟩)
#guard outcome "q[pick(g)] = 2" matches some (.finished _)
-- A literal's elements, and a subscript with a setter, convert late.
#guard outcome "l[[h]] = zz" matches some (.rejected ⟨"t", .unknownVariable _⟩)
#guard mismatch "l[[pick(h)]] = zz"
#guard outcome "q[r[h]] = zz" matches some (.rejected ⟨"t", .unknownVariable _⟩)
#guard mismatch "q[r[pick(h)]] = zz"

-- A real misfit, or another error, after a mismatch that waits comes first.
#guard mismatch "l[[h, 1]] = zz"
#guard outcome "l[[r[h], zz]] = q.nope" matches some (.rejected ⟨"t", .unknownVariable _⟩)
-- A subscript read late waits for the arguments after it in any call.
#guard outcome "print(max2(q[h], zz))" matches some (.rejected ⟨"t", .unknownVariable _⟩)
#guard mismatch "print(max2(q[h], 2))"
-- A literal that has a type converts each element at once, unlike others.
#guard mismatch "var y: List[Int] = [q[h], zz]"
#guard mismatch "var y: List[List[Int]] = [[q[h], zz]]"
#guard outcome "var y = [q[h], zz]" matches some (.rejected ⟨"t", .unknownVariable _⟩)
#guard mismatch "var y: Int = [q[h], zz]"
#guard outcome "var y = l[[q[h], zz]]" matches some (.rejected ⟨"t", .unknownVariable _⟩)
#guard outcome "print([1, 2] == [q[h], zz])" matches some (.rejected ⟨"t", .unknownVariable _⟩)
-- The literal on the left of an operator is built before the operator is found.
#guard mismatch "print([q[h], 2] + 1)"
#guard outcome "print([q[h], 2] + zz)" matches some (.rejected ⟨"t", .unknownVariable _⟩)
-- A function's name converts as an index, read or assigned.
#guard outcome "print(q[apply])" matches some (.finished _)
#guard outcome "q[apply] = 2" matches some (.finished _)

end MojoGrimoireTest.Check.SetterIndexRename
