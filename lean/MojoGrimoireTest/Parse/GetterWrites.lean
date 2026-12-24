import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of changes to the members of what a struct's subscript gives (#1599).
Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/struct-subscripts/writes_*` records it.
-/

namespace MojoGrimoireTest.Parse.GetterWrites

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp

/-- A struct with fields, `H`, whose field `t` prints when it dies; one whose
subscripts are read late, `Q`; one whose subscripts are a `Q`, `O`; one whose
subscripts are integers, `C`; one that takes its index for itself, `K`; two with
two indices, of which `M` gives a `Q` and `P` an integer; `B`, whose getter
returns a reference; and functions that print. -/
private def lib : List String := [
  "struct T(ImplicitlyCopyable):", "    var n: Int",
  "    def __init__(out self, n: Int):", "        self.n = n",
  "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
  "    def bump(mut self, k: Int) -> Int:", "        self.n += k", "        return self.n",
  "struct H(Copyable):", "    var n: Int", "    var m: Int",
  "    def __init__(out self, n: Int):", "        self.n = n", "        self.m = n + 1",
  "@fieldwise_init", "struct Q(Copyable):", "    var n: Int",
  "    def __getitem__(self, i: Int) -> H:", "        print(\"get\", i)", "        return H(self.n + i)",
  "    def __setitem__(mut self, i: Int, v: H):",
  "        print(\"set\", i, v.n, v.m)", "        self.n = v.n",
  "@fieldwise_init", "struct O(Copyable):", "    var n: Int",
  "    def __getitem__(self, i: Int) -> Q:", "        print(\"outer\", i)", "        return Q(self.n + i)",
  "    def __setitem__(mut self, i: Int, v: Q):", "        print(\"store\", i, v.n)", "        self.n = v.n",
  "@fieldwise_init", "struct W(Copyable):", "    var n: Int",
  "    def __getitem__(self, i: Int) -> T:", "        print(\"read\", i)", "        return T(self.n + i)",
  "    def __setitem__(mut self, i: Int, v: T):", "        print(\"write\", i, v.n)", "        self.n = v.n",
  "@fieldwise_init", "struct C(Copyable):", "    var n: Int",
  "    def __getitem__(self, i: Int) -> Int:", "        print(\"count\", i)", "        return self.n + i",
  "    def __setitem__(mut self, i: Int, v: Int):", "        print(\"keep\", i, v)", "        self.n = v",
  "struct K(Copyable):", "    var n: Int", "    def __init__(out self):", "        self.n = 0",
  "    def __getitem__(self, var i: T) -> Q:", "        print(\"take\", i.n)", "        return Q(self.n)",
  "    def __setitem__(mut self, var i: T, v: Q):", "        print(\"put\", i.n, v.n)", "        self.n = v.n",
  "@fieldwise_init", "struct M(Copyable):", "    var n: Int",
  "    def __getitem__(self, i: Int, j: Int) -> Q:", "        print(\"at\", i, j)", "        return Q(self.n + i + j)",
  "    def __setitem__(mut self, i: Int, j: Int, v: Q):", "        print(\"put at\", i, j, v.n)", "        self.n = v.n",
  "@fieldwise_init", "struct P(Copyable):", "    var n: Int",
  "    def __getitem__(self, i: Int, j: Int) -> Int:", "        print(\"pair\", i, j)", "        return self.n + i + j",
  "    def __setitem__(mut self, i: Int, j: Int, v: Int):", "        print(\"keep pair\", i, j, v)", "        self.n = v",
  "@fieldwise_init", "struct B(Copyable):", "    var n: Int",
  "    def __getitem__(ref self, i: Int, j: Int) -> ref [self] Int:", "        print(\"borrow\", i, j)", "        return self.n",
  "    def __setitem__(mut self, i: Int, j: Int, v: Int):", "        print(\"put back\", i, j, v)", "        self.n = v",
  "def num(n: Int) -> Int:", "    print(\"num\", n)", "    return n",
  "def inc(mut a: Int, b: Int):", "    print(\"inc\", a, b)", "    a += b",
  "def make() -> Q:", "    return Q(5)"]

/-- What `main` prints for the lines `body`, after it makes one of each struct,
or the class of the error that the program has, if that is `immutablePlace` or
`uninitializedUse`. -/
private def outcome (body : List String) : Option (List String) :=
  let main := ["def main():", "    var q = Q(5)", "    var o = O(50)", "    var w = W(20)",
    "    var c = C(30)", "    var k = K()", "    var m = M(60)", "    var p = P(70)", "    var b = B(80)"]
  match parseSubset ("\n".intercalate (lib ++ main ++ body.map ("    " ++ ·))) with
  | .ok prog => match run prog 1000000 with
    | .finished ls => some ls
    | .rejected ⟨_, .immutablePlace _⟩ => some ["immutablePlace"]
    | .rejected ⟨_, .uninitializedUse _⟩ => some ["uninitializedUse"]
    | _ => none
  | .error _ => none

-- One getter and one setter, after the index and the value.
#guard outcome ["q[num(1)].n = num(3)"] == some ["num 1", "num 3", "get 1", "set 1 3 7"]
#guard outcome ["q[1].n += num(3)"] == some ["num 3", "get 1", "get 1", "set 1 9 7"]
#guard outcome ["q[1].n = q[2].n"] == some ["get 1", "get 2", "set 1 7 7"]

-- A part given to a `mut` parameter is copied, and stored after the call.
#guard outcome ["inc(q[1].n, num(2))"] == some ["num 2", "get 1", "inc 6 2", "get 1", "set 1 8 7"]
#guard outcome ["swap(q[1].n, q[1].m)"] ==
  some ["get 1", "get 1", "get 1", "set 1 6 6", "get 1", "set 1 7 8"]

-- A subscript of a subscript is stored at both levels.
#guard outcome ["o[1][2].n = 9"] == some ["outer 1", "get 2", "outer 1", "set 2 9 54", "store 1 9"]
#guard outcome ["print(w[1].bump(2))"] == some ["read 1", "write 1 23", "del 23", "23"]

-- An index is read by each call of the getter and the setter.
#guard outcome ["q[q[2].n].n = 3"] == some ["get 2", "get 7", "get 2", "set 7 3 13"]
#guard outcome ["var i = 1", "i, q[i].n = 3, 4"] == some ["get 3", "set 3 4 9"]

-- The last index of a write is read by the setter alone.
#guard outcome ["o[1][c[num(2)]].n = 3"] ==
  some ["num 2", "outer 1", "count 2", "get 32", "count 2", "outer 1", "set 32 3 84", "store 1 3"]

-- A value made for an index that the getter takes is not there for the setter.
#guard outcome ["k[T(1)].n = 2"] == some ["uninitializedUse"]
#guard outcome ["var x = T(1)", "k[x].n = 2"] == some ["take 1", "del 1", "del 1", "put 1 2", "del 1"]

-- A subscript with two indices follows the same rules.
#guard outcome ["print(m[num(1), 2].n - num(3))"] == some ["num 1", "num 3", "at 1 2", "60"]
#guard outcome ["m[num(1), 2].n = num(3)"] == some ["num 1", "num 3", "at 1 2", "put at 1 2 3"]
#guard outcome ["m[1, 2][3].n += num(4)"] ==
  some ["num 4", "at 1 2", "get 3", "at 1 2", "get 3", "at 1 2", "set 3 70 67", "put at 1 2 70"]
#guard outcome ["inc(m[1, num(2)].n, 3)"] == some ["num 2", "at 1 2", "inc 63 3", "at 1 2", "put at 1 2 66"]
#guard outcome ["var i = 1", "i, m[i, i].n = 3, 4"] == some ["at 3 3", "put at 3 3 4"]
#guard outcome ["p[num(1), 2] += num(3)"] == some ["num 1", "num 3", "pair 1 2", "keep pair 1 2 76"]

#guard outcome ["p[1, 2] += p[3, 4]"] == some ["pair 3 4", "pair 1 2", "keep pair 1 2 150"]
#guard outcome ["print(m[1, 2].copy().n)"] == some ["at 1 2", "63"]

-- A reference that the getter returns is changed itself, with no setter.
#guard outcome ["b[num(1), 2] += num(3)", "print(b.n)"] == some ["num 1", "num 3", "borrow 1 2", "83"]
#guard outcome ["b[1, 2] = 3"] == some ["put back 1 2 3"]

-- `ref` binds what the getter returns, and nothing is stored back.
#guard outcome ["ref h = b[1, 2]", "h = 9", "print(b.n)"] == some ["borrow 1 2", "9"]
#guard outcome ["ref h = m[num(1), 2]", "h.n = 9", "print(h.n)"] == some ["num 1", "at 1 2", "9"]

-- The index is evaluated before a conditional value, and read once for the
-- getter and once for the setter when a getter gives it.
#guard outcome ["p[num(1), 2] = 3 if num(0) == 0 else 4"] == some ["num 1", "num 0", "keep pair 1 2 3"]
#guard outcome ["c[num(1)] = 3 if num(0) == 0 else 4"] == some ["num 1", "num 0", "keep 1 3"]
#guard outcome ["c[q[1].n] += 1"] == some ["get 1", "count 6", "get 1", "keep 6 37"]

-- A literal of an expected type makes its values before it calls the getters
-- whose fields it reads.
#guard outcome ["var v: List[Int] = [q[1].n, c[2]]", "print(v[0], v[1])"] == some ["count 2", "get 1", "6 32"]
#guard outcome ["var v = [q[1].n, c[2]]", "print(v[0], v[1])"] == some ["get 1", "count 2", "6 32"]
#guard outcome ["var v: List[List[Int]] = [[q[1].n, c[2]], [num(3)]]", "print(v[0][1])"] ==
  some ["count 2", "get 1", "num 3", "32"]

-- An unpacking assignment reads both values before it stores.
#guard outcome ["q[1].n, q[2].n = q[2].n, q[1].n"] ==
  some ["get 2", "get 1", "get 1", "set 1 7 7", "get 2", "set 2 6 10"]

-- The value that a call gives cannot change.
#guard outcome ["make()[1].n = 3"] == some ["immutablePlace"]

end MojoGrimoireTest.Parse.GetterWrites
