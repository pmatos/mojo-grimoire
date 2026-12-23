import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-! Loops over the iterators of a program (#2047). Each outcome is the pinned
compiler's. -/

namespace MojoGrimoireTest.Parse.OwnIterators

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def outcome (source : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate source)).toOption.map (run · 100000)

private def finishes (source lines : List String) : Bool :=
  outcome source == some (.finished lines)

private def rejects (source : List String) (p : CheckError → Bool) : Bool :=
  match parseSubset ("\n".intercalate source) with
  | .error (.rejected r) => p r.error
  | .error _ => false
  | .ok prog => match run prog 100000 with
    | .rejected r => p r.error
    | _ => false

-- `else` runs when the iterator has nothing left, and not after a `break`.
#guard finishes
  ["@fieldwise_init", "struct It(Movable):", "    var i: Int", "    var n: Int",
   "    def __next__(mut self) raises StopIteration -> Int:",
   "        if self.i == self.n: raise StopIteration()", "        self.i += 1",
   "        return self.i - 1", "@fieldwise_init", "struct R(Movable):", "    var n: Int",
   "    def __iter__(self) -> It:", "        print(\"iter\")", "        return It(0, self.n)",
   "def main():", "    var last = 0", "    for x in R(2):", "        print(x)",
   "        last = x", "    else:", "        print(\"end\", last)", "    for x in R(5):",
   "        if x == 1:", "            print(\"r\", x)", "            break", "    else:",
   "        print(\"no\")"]
  ["iter", "0", "1", "end 1", "iter", "r 1"]
-- A temporary dies after `__iter__`, and the iterator when no round follows.
#guard finishes
  ["struct It(Movable):", "    var i: Int", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.i = 0", "        self.n = n",
   "    def __deinit__(deinit self): print(\"del It\", self.i)",
   "    def __next__(mut self) raises StopIteration -> Int:",
   "        if self.i == self.n: raise StopIteration()", "        self.i += 1",
   "        return self.i - 1", "@fieldwise_init", "struct R(Movable):", "    var n: Int",
   "    def __deinit__(deinit self): print(\"del R\")", "    def __iter__(self) -> It:",
   "        print(\"iter\")", "        return It(self.n)", "def main():",
   "    for x in R(2): print(x)", "    print(\"mid\")", "    var r = R(9)", "    for x in r:",
   "        print(x)", "        break", "    print(\"end\")"]
  ["iter", "del R", "0", "1", "del It 2", "mid", "iter", "del R", "del It 1", "0", "end"]
-- A `__next__` that does not raise.
#guard finishes
  ["@fieldwise_init", "struct R(Copyable):", "    var i: Int",
   "    def __iter__(self) -> Self: return self.copy()", "    def __next__(mut self) -> Int:",
   "        self.i -= 1", "        return self.i", "def main():", "    for x in R(3):",
   "        print(x)", "        if x < 0: break"]
  ["2", "1", "0", "-1"]
-- The loop owns the element. One that is not read dies before the body.
#guard finishes
  ["struct V(Movable):", "    var n: Int", "    def __init__(out self, n: Int):",
   "        print(\"new\", n)", "        self.n = n",
   "    def __deinit__(deinit self): print(\"del\", self.n)", "@fieldwise_init",
   "struct R(Copyable):", "    var i: Int", "    def __iter__(self) -> Self: return self.copy()",
   "    def __next__(mut self) raises StopIteration -> V:",
   "        if self.i == 2: raise StopIteration()", "        self.i += 1",
   "        return V(self.i - 1)", "def main():", "    for v in R(0):",
   "        if v.n == 0: print(v.n)", "    for var v in R(0):", "        v.n = 7",
   "        print(v.n)"]
  ["new 0", "0", "del 0", "new 1", "del 1", "new 0", "7", "del 7", "new 1", "7", "del 7"]
-- A place is borrowed, and `r^` is given away.
#guard finishes
  ["@fieldwise_init", "struct It(Movable):", "    var i: Int",
   "    def __next__(mut self) raises StopIteration -> Int:",
   "        if self.i == 0: raise StopIteration()", "        self.i -= 1",
   "        return self.i + 1", "@fieldwise_init", "struct R(Movable):", "    var how: String",
   "    def __iter__(ref self) -> It:", "        print(\"borrow\", end=\" \")",
   "        return It(1)", "    def __iter__(var self) -> It:",
   "        print(\"own\", end=\" \")", "        return It(1)", "def main():",
   "    var r = R(\"\")", "    for x in r: print(x)", "    for x in r^: print(x)"]
  ["borrow 1", "own 1"]
-- With the traits of the library, `next(it)` and a comprehension.
#guard finishes
  ["@fieldwise_init", "struct It(Iterator):", "    comptime Element = Int", "    var i: Int",
   "    def __next__(mut self) raises StopIteration -> Int:",
   "        if self.i == 2: raise StopIteration()", "        self.i += 1",
   "        return self.i - 1", "@fieldwise_init", "struct R(Iterable):",
   "    comptime IteratorType[m: Bool, //, o: Origin[mut=m]]: Iterator = It", "    var n: Int",
   "    def __iter__(ref self) -> Self.IteratorType[origin_of(self)]: return It(0)",
   "def main():", "    var r = R(1)", "    for x in r: print(x)", "    var it = r.__iter__()",
   "    try:", "        print(next(it), next(it))", "        print(next(it))",
   "    except StopIteration:", "        print([x * 2 for x in r])", "    it = It(1)",
   "    try:", "        print(next(it), end=\" \")", "        _ = next(it)", "    except e:",
   "        print(e)"]
  ["0", "1", "0 1", "[0, 2]", "1 StopIteration"]
-- `next` of an iterator of the library raises the same type.
#guard finishes
  ["def main():", "    var r = range(1)", "    try:", "        print(\"stop\", next(r))",
   "        print(next(r))", "    except StopIteration:", "        pass"]
  ["stop 0"]
#guard rejects
  ["@fieldwise_init", "struct R(Movable):", "    var i: Int",
   "    def __next__(mut self) raises StopIteration -> Int: raise StopIteration()",
   "def main():", "    for x in R(1): print(x)"] (· matches .missingMethod _ "__iter__")
#guard rejects
  ["@fieldwise_init", "struct R(Copyable):", "    var i: Int",
   "    def __iter__(self) -> Self: return self.copy()",
   "    def __next__(mut self) raises StopIteration -> Int: raise StopIteration()",
   "def main():", "    for x in R(1): x += 1"] (· matches .immutablePlace ..)
#guard rejects
  ["@fieldwise_init", "struct R(Iterator):", "    var i: Int",
   "    def __next__(mut self) raises StopIteration -> Int: raise StopIteration()",
   "def main():", "    print(1)"] (· matches .traitConformance ..)

end MojoGrimoireTest.Parse.OwnIterators
