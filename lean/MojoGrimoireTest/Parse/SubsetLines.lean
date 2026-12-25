import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of where a program outside the subset is reported (#180): the line
where the statement that holds the first construct starts, in the order of
the file, for a construct that the walk with types finds and one that the
walk without them finds (`Stmt.outside`), and which of the two comes first.
-/

namespace MojoGrimoireTest.Parse.SubsetLines

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- Why the driver does not read the program whose lines are `ls`. -/
private def readError (ls : List String) : Option ReadError :=
  match readLines ls with
  | .error e => some e
  | .ok _ => none

/-- Whether the program whose lines are `ls` is outside the subset as the
construct `m`, at the line `n`. -/
private def outside (ls : List String) (n : Nat) (m : String) : Bool :=
  readError ls == some (.outside ⟨n, m⟩)

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match readLines ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- A member of a String that the model lacks. -/
private def reserveMember : String := outsideStringMember "resize"

/-- The overloaded function `f`, which returns a reference, used as a value, which the
walk without types finds. -/
private def fValue : String := outsideFunValue "f"

/-- A struct and two functions, on lines 1 to 5, then `main`, on line 6,
whose body is `body`, from line 7. -/
private def inMain (body : List String) : List String :=
  ["@fieldwise_init", "struct P(Copyable):", "    var x: Int",
   "def f(mut x: List[Int]) -> ref[x] List[Int]: return x",
   "def f(mut x: String) -> ref[x] String: return x",
   "def main():"] ++ body.map ("    " ++ ·)

-- The line is where the statement that holds the construct starts: in an
-- `if`'s condition, a block, an `elif`, an `else`, a `while`, a block on the
-- line of its `:`, and a statement that goes on over several lines.
#guard runLines (inMain ["if len(range(2)) == 2:", "    print(1)"]) == some (.finished ["1"])
#guard outside (inMain ["if String(1).resize(2):", "    pass"]) 7 reserveMember
#guard outside (inMain ["if True:", "    pass", "elif String(1).resize(2):", "    pass"]) 9
  reserveMember
#guard outside (inMain ["if True:", "    pass", "elif False:", "    pass", "else:",
  "    var s = String(1).resize(2)"]) 12 reserveMember
#guard outside (inMain ["var i = 0", "while i < 1:", "    i += 1", "    print(String(1).resize(2))"])
  10 reserveMember
#guard runLines (inMain ["if True: var r = len(range(1))"]) == some (.finished [])
#guard outside (inMain ["if True: var r = String(1).resize(2)"]) 7 reserveMember
#guard outside (inMain ["print(1,", "  String(1).resize(2))"]) 7 reserveMember
-- The same lines for a construct that needs no types.
#guard outside (inMain ["if True:", "    pass", "elif f:", "    pass"]) 9 fValue
#guard outside (inMain ["if True:", "    pass", "elif False:", "    pass", "else:",
  "    print(f)"]) 12 fValue
#guard outside (inMain ["var i = 0", "while i < 1:", "    i += 1", "    print(f)"]) 10 fValue
#guard outside (inMain ["print(1,", "  f)"]) 7 fValue
-- Of the two walks, the first construct in the file wins, and a loop
-- header comes before a construct that needs no types on its line.
#guard outside (inMain ["print(f)", "print(String(1).resize(2))"]) 7 fValue
#guard outside (inMain ["print(String(1).resize(2))", "print(f)"]) 7 reserveMember
#guard outside (inMain ["for i in len(3).x: print(f)"]) 7 outsideFor

-- The first construct in the order of the file is reported: in a method
-- before `main`, or in a destructor that a struct declares before its
-- initializer.
#guard outside ["struct S(Movable):", "    var n: Int", "    def k(self) -> Int:",
  "        return len(String(1).resize(2))", "    def m(self) -> Int:",
  "        return String(1).resize(2)", "    def __init__(out self):",
  "        self.n = String(1).resize(2)", "def main():", "    print(String(1).resize(2))"] 4 reserveMember
#guard outside ["def main():", "    print(1)", "struct S(Movable):", "    var n: Int",
  "    def __deinit__(deinit self):", "        print(String(1).resize(2))",
  "    def __init__(out self):", "        self.n = String(1).resize(2)"] 6 reserveMember
-- A length in those positions leaves the other as the first exclusion.
#guard outside ["struct S(Movable):", "    var n: Int", "    def m(self) -> Int:",
  "        return len(range(1))", "    def __init__(out self):",
  "        self.n = String(1).resize(2)", "def main():", "    print(String(1).resize(2))"] 6 reserveMember
#guard outside ["def main():", "    print(1)", "struct S(Movable):", "    var n: Int",
  "    def __deinit__(deinit self):", "        print(String(1).resize(2))",
  "    def __init__(out self):", "        self.n = len(range(1))"] 6 reserveMember
#guard outside ["def f(mut x: List[Int]) -> ref[x] List[Int]: return x",
   "def f(mut x: String) -> ref[x] String: return x",
  "struct S(Movable):", "    var n: Int",
  "    def __deinit__(deinit self):", "        print(f)",
  "    def __init__(out self):", "        self.n = String(1).resize(2)", "def main():", "    pass"]
  6 fValue
-- Whatever other error the program has, before the construct or after it.
#guard outside (inMain ["print(nope)", "var s = String(1).resize(2)", "var t: Int = True"]) 8
  reserveMember
-- A syntax error anywhere comes first, since the program is parsed whole.
#guard readError (inMain ["var s = String(1).resize(2)", "var = 1"]) ==
  some (.syntax ⟨8, "expected an expression"⟩)

end MojoGrimoireTest.Parse.SubsetLines
