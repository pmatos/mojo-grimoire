import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the members of what a struct's subscript gives (#1599). Each expected
outcome is the compiler's (the pinned nightly), as
`tests/sweep/struct-subscripts/getters_*` records it.
-/

namespace MojoGrimoireTest.Parse.GetterMembers

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- A struct with fields, `H`; one whose subscripts are read late, `Q`; one with
a getter only, `G`; one whose subscripts are a `Q`, `O`; and functions that
print. -/
private def lib : List String := [
  "struct H(Copyable):", "    var n: Int", "    var s: String", "    var xs: List[Int]",
  "    def __init__(out self, n: Int):",
  "        self.n = n", "        self.s = \"abc\"", "        self.xs = [n, n + 1]",
  "    def add(self, k: Int) -> Int:", "        return self.n + k",
  "@fieldwise_init", "struct Q(Copyable):", "    var n: Int",
  "    def __getitem__(self, i: UInt32) -> H:",
  "        print(\"get\", i)", "        return H(self.n + Int(i))",
  "    def __setitem__(mut self, i: UInt32, v: H):", "        self.n = v.n",
  "@fieldwise_init", "struct G(Copyable):", "    var n: Int",
  "    def __getitem__(self, i: String) -> H:", "        print(\"get\", i)", "        return H(self.n)",
  "@fieldwise_init", "struct O(Copyable):", "    var n: Int",
  "    def __getitem__(self, i: Int) -> Q:", "        print(\"outer\", i)", "        return Q(self.n + i)",
  "    def __setitem__(mut self, i: Int, v: Q):", "        self.n = v.n",
  "def num(n: Int) -> Int:", "    print(\"num\", n)", "    return n",
  "def two(a: Int, b: Int):", "    print(\"two\", a, b)"]

/-- What `main` prints for the lines `body`, after it makes one of each struct. -/
private def printed (body : List String) : Option (List String) :=
  let main := ["def main():", "    var q = Q(5)", "    var g = G(7)", "    var o = O(50)"]
  match parseSubset ("\n".intercalate (lib ++ main ++ body.map ("    " ++ ·))) with
  | .ok prog => match run prog 1000000 with
    | .finished ls => some ls
    | _ => none
  | .error _ => none

-- A field, an element or a method, whatever the type of the index.
#guard printed ["print(q[UInt32(1)].n)"] == some ["get 1", "6"]
#guard printed ["var k = String(\"a\")", "print(g[k].n)"] == some ["get a", "7"]
#guard printed ["print(q[1].xs[1])"] == some ["get 1", "7"]
#guard printed ["print(g[\"b\"].s.byte_length())"] == some ["get b", "3"]
#guard printed ["var y = q[1].n", "print(y)"] == some ["get 1", "6"]

-- With a setter, the getter waits for the operands on its right.
#guard printed ["two(q[1].n, num(2))"] == some ["num 2", "get 1", "two 6 2"]
#guard printed ["print(q[1].n + num(2))"] == some ["num 2", "get 1", "8"]
#guard printed ["print(q[1].add(num(2)))"] == some ["num 2", "get 1", "8"]
-- With none, it is a call like any other.
#guard printed ["two(g[\"a\"].n, num(2))"] == some ["get a", "num 2", "two 7 2"]
-- An element of a list in the field is found in its turn.
#guard printed ["two(q[1].xs[0], num(2))"] == some ["get 1", "num 2", "two 6 2"]

-- A subscript of a subscript.
#guard printed ["two(o[1][2].n, num(3))"] == some ["num 3", "outer 1", "get 2", "two 53 3"]

end MojoGrimoireTest.Parse.GetterMembers
