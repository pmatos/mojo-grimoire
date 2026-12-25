import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
What the driver does with a program that a test writes as a list of its
lines: how it reads the program, and what a run of it gives. Tests of source
programs share these definitions, so that no test module has its own copy of
the reader, the fuel or the shape of an error.
-/

namespace MojoGrimoireTest.SourceLines

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read, for a syntax error or a
construct outside the subset. -/
def runLines (ls : List String) : Option Outcome :=
  match readLines ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- Whether the program whose lines are `ls` is a syntax error at the line
`n`. -/
def syntaxAt (ls : List String) (n : Nat) : Bool :=
  match readLines ls with
  | .error (.syntax e) => e.line == n
  | _ => false

/-- Whether the program whose lines are `ls` is a syntax error at the line
`n` with the message `m`. -/
def syntaxErr (ls : List String) (n : Nat) (m : String) : Bool :=
  match readLines ls with
  | .error (.syntax e) => e == ⟨n, m⟩
  | _ => false

/-- Whether the program whose lines are `ls` is outside the subset as the
construct `m`, at the line `n`. -/
def outside (ls : List String) (n : Nat) (m : String) : Bool :=
  match readLines ls with
  | .error e => e == .outside ⟨n, m⟩
  | .ok _ => false

/-- `main`, on line 1, whose body is `body`, from line 2. -/
def inMain (body : List String) : List String :=
  "def main():" :: body.map ("    " ++ ·)

-- A program that is read runs to its outcome, an error of the check included.
#guard runLines (inMain ["print(1)", "print(2)"]) == some (.finished ["1", "2"])
#guard runLines (inMain ["print(x)"]) == some (.rejected ⟨"main", .unknownVariable "x"⟩)

-- One that is not read has no outcome, but an error at a line.
#guard runLines (inMain ["print(1", "print(2)"]) == none
#guard runLines ["fn main():", "    print(1)"] == none

-- A syntax error is told by its line, and by its message too.
#guard syntaxAt ["fn main():", "    print(1)"] 1
#guard !syntaxAt ["fn main():", "    print(1)"] 2
#guard syntaxErr ["fn main():", "    print(1)"] 1 "`fn` has been removed; use `def` instead"
#guard !syntaxErr ["fn main():", "    print(1)"] 1 "another message"

-- A construct outside the subset is no syntax error, and the reverse.
#guard outside (["def f(out self: Int):", "    self = 1"] ++ inMain ["pass"]) 1 outsideOutSelf
#guard !outside (["def f(out self: Int):", "    self = 1"] ++ inMain ["pass"]) 2 outsideOutSelf
#guard !syntaxAt (["def f(out self: Int):", "    self = 1"] ++ inMain ["pass"]) 1
#guard !outside ["fn main():", "    print(1)"] 1 outsideOutSelf

-- A program that is read has neither.
#guard !syntaxAt (inMain ["print(1)"]) 2
#guard !outside (inMain ["print(1)"]) 2 outsideOutSelf

end MojoGrimoireTest.SourceLines
