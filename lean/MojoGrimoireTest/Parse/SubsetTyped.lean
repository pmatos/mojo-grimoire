import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the two constructs outside the subset that need the types of the
program (`MojoGrimoire.Parse.typedOutsideSubset`): a member of a list whose
types the model does not have yet (#911), and a call of a function that
declares `raises` in a function that does not (#938).
-/

namespace MojoGrimoireTest.Parse.SubsetTyped

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- Whether the program whose lines are `ls` is read. -/
private def reads (ls : List String) : Bool :=
  readLines ls matches .ok _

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

/-- `main`, on line 1, with a list `xs` on line 2, then `body`. -/
private def withList (body : List String) : List String :=
  ["def main():", "    var xs: List[Int] = [1, 2, 3]"] ++ body.map ("    " ++ ·)

-- The members of a list whose types the model lacks, called or not, read
-- or assigned, also inside an argument or a nested list's element.
#guard outside (withList ["print(xs.index(2))"]) 3 (outsideListMember "index")
#guard outside (withList ["print(xs.try_index(2))"]) 3 (outsideListMember "try_index")
#guard outside (withList ["_ = xs.__iter__()"]) 3 (outsideListMember "__iter__")
-- `byte_length` is modelled when it is called (#1218); a use without a
-- call is a bound method, which is not (#935).
#guard outside (withList ["print(xs.byte_length)"]) 3 (outsideListMember "byte_length")
#guard outside (withList ["var f = xs.byte_length"]) 3 (outsideListMember "byte_length")
#guard outside (withList ["ref f = xs.byte_length"]) 3 (outsideListMember "byte_length")
#guard outside (withList ["_ = xs.byte_length"]) 3 (outsideListMember "byte_length")
#guard outside (withList ["xs.byte_length"]) 3 (outsideListMember "byte_length")
#guard outside (withList ["xs.byte_length = 1"]) 3 (outsideListMember "byte_length")
#guard outside (withList ["xs.byte_length += 1"]) 3 (outsideListMember "byte_length")
#guard outside (withList ["var ys: List[List[Int]] = [[1]]", "print(ys[0].byte_length)"]) 4
  (outsideListMember "byte_length")
-- So is a call on a list whose element type has no layout.
#guard outside ["def f(xs: List[String]):", "    print(xs.byte_length())", "def main():", "    pass"] 2
  (outsideListMember "byte_length")
#guard outside (withList ["xs.__init__()"]) 3 (outsideListMember "__init__")
#guard outside (withList ["print(xs._len)"]) 3 (outsideListMember "_len")
#guard outside (withList ["xs._len = 2"]) 3 (outsideListMember "_len")
#guard outside (withList ["print(len(xs), xs._realloc(10))"]) 3 (outsideListMember "_realloc")
#guard outside (withList ["var ys: List[List[Int]] = [[1]]", "print(ys[0]._len)"]) 4
  (outsideListMember "_len")
#guard outside (withList ["if xs.index(1) == 0:", "    pass"]) 3 (outsideListMember "index")
#guard outside (withList ["var k = 0", "while k < 1:", "    k += xs.index(1)"]) 5
  (outsideListMember "index")
-- The first in the file wins, over a string literal on a later line too.
#guard outside (withList ["print(xs._len)", "var s = \"a\""]) 3 (outsideListMember "_len")
#guard outside (withList ["var s = \"a\"", "print(xs._len)"]) 3 outsideString
-- In a function never called, and inside a struct's method.
#guard outside ["def f(xs: List[Int]) -> Int:", "    return xs.index(1)",
  "def main():", "    pass"] 2 (outsideListMember "index")
#guard outside ["struct S:", "    var xs: List[Int]", "    def __init__(out self):",
  "        self.xs = [1]", "    def n(self) -> Int:", "        return self.xs._len",
  "def main():", "    pass"] 6 (outsideListMember "_len")
-- A name that a list lacks, misspelt or of a method the model has, is read,
-- and validation reports it; so is a struct's own member of such a name.
#guard reads (withList ["print(xs.find(2))"])
#guard reads (withList ["print(xs._data)"])
#guard reads (withList ["xs.extend([4])"])
#guard reads ["struct S:", "    var _len: Int", "    def __init__(out self):",
  "        self._len = 3", "    def index(self) -> Int:", "        return self._len",
  "def main():", "    var s = S()", "    print(s._len, s.index())"]

/-- A raising function `boom` on lines 1 and 2, a struct `S` whose
initializer, `m` and `__add__` raise, on lines 3 to 10, then the
function `main` on line 11, raising when `raises` holds, whose body is
`body`, from line 12. -/
private def raising (raises : Bool) (body : List String) : List String :=
  ["def boom(x: Int) raises -> Int:", "    return x",
   "struct S:", "    var v: Int",
   "    def __init__(out self, v: Int) raises:", "        self.v = v",
   "    def m(self) raises -> Int:", "        return self.v",
   "    def __add__(self, o: S) raises -> S:", "        return S(self.v + o.v)",
   if raises then "def main() raises:" else "def main():"] ++ body.map ("    " ++ ·)

-- A call that may raise, in a function that does not: a free function's,
-- an initializer's, a method's and an operator's.
#guard outside (raising false ["print(boom(1))"]) 12 (outsideRaisingCall "boom")
#guard outside (raising false ["var s = S(1)"]) 12 (outsideRaisingCall "S.__init__")
#guard outside (raising false ["_ = boom(1)"]) 12 (outsideRaisingCall "boom")
#guard outside (raising false ["var k = 0", "while boom(k) < 1:", "    k += 1"]) 13
  (outsideRaisingCall "boom")
-- The same calls in a function that raises are in the subset, and run.
#guard runLines (raising true ["print(boom(1))"]) == some (.finished ["1"])
#guard runLines (raising true ["var s = S(4)", "var t = s + s", "print(s.m(), t.v)"]) ==
  some (.finished ["4 8"])
-- A raising function that is not called, a variable that hides it, and a
-- struct method of the same name as a raising free function.
#guard runLines (raising false ["print(2)"]) == some (.finished ["2"])
#guard runLines (raising false ["var boom = 3", "print(boom)"]) == some (.finished ["3"])
#guard runLines ["def m() raises -> Int:", "    return 1", "struct T:", "    var v: Int",
  "    def __init__(out self, v: Int):", "        self.v = v",
  "    def m(self) -> Int:", "        return self.v",
  "def main():", "    var t = T(3)", "    print(t.m())"] == some (.finished ["3"])
-- Of an overloaded name, only a call of the overload that raises counts,
-- the second declaration's as well as the first's.
private def overloads (raisingFirst : Bool) (arg : String) : List String :=
  [if raisingFirst then "def f(x: Int) raises -> Int:" else "def f(x: Int) -> Int:", "    return x",
   if raisingFirst then "def f(x: Bool) -> Int:" else "def f(x: Bool) raises -> Int:", "    return 7",
   "def main():", s!"    print(f({arg}))"]
#guard runLines (overloads true "True") == some (.finished ["7"])
#guard outside (overloads true "1") 6 (outsideRaisingCall "f")
#guard runLines (overloads false "1") == some (.finished ["1"])
#guard outside (overloads false "True") 6 (outsideRaisingCall "f")

end MojoGrimoireTest.Parse.SubsetTyped
