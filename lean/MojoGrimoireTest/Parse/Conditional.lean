import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of conditional expressions, `a if c else b` (#1753): their syntax, the
type of the two arms, the conditionals that are a reference to one of two
places, and what the others copy, move and destroy. Each expected outcome is
the compiler's (the pinned nightly), as `tests/sweep/ternary/` and
`tests/sweep/ternary-types/` record it, and that folder's README lists the
syntax errors.
-/

namespace MojoGrimoireTest.Parse.Conditional

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `T` prints its copies, moves and
death. -/
private def pre : List String :=
  ["struct T(ImplicitlyCopyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        print(\"copy\", copy.n)",
   "        self.n = copy.n + 100",
   "    def __init__(out self, *, deinit move: Self):", "        print(\"move\", move.n)",
   "        self.n = move.n",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "def use(t: T):", "    print(\"use\", t.n)",
   "def note(n: Int) -> Int:", "    print(\"note\", n)", "    return n",
   "def yes(c: Bool) -> Bool:", "    print(\"test\")", "    return c"]

/-- The source of `pre` and a `main` whose body is `body`. -/
private def source (body : List String) : String :=
  "\n".intercalate (pre ++ "def main():" :: body.map ("    " ++ ·)) ++ "\n"

/-- Parses and runs the program of `body`; a syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match parse (source body) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for a `main` whose body is `body`. -/
private def rejection (body : List String) : Option CheckError :=
  match parse (source body) with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

/-- Whether the program of `body` is a syntax error. -/
private def misread (body : List String) : Bool := (parse (source body)) matches .error _

-- The condition runs first, then the arm that it chooses alone.
#guard runMain ["print(note(1) if yes(True) else note(2))"] == some (.finished ["test", "note 1", "1"])
#guard runMain ["print(note(1) if yes(False) else note(2) if yes(False) else note(3))"] ==
  some (.finished ["test", "test", "note 3", "3"])
#guard runMain ["print(note(0), note(1) if yes(True) else 2, note(3))"] ==
  some (.finished ["note 0", "test", "note 1", "note 3", "0 1 3"])

-- It binds more loosely than the operators, and the comma ends it.
#guard (rejection ["var b = 2", "print(1 if False else b == 2)"]) matches some (.typeMismatch ..)
#guard runMain ["var a, b = 1 if True else 2, 3", "print(a, b)"] == some (.finished ["1 3"])
#guard runMain ["print((1 if True else 2) + 5)"] == some (.finished ["6"])

-- Its lines: `else` may start one at any indentation, `if` a deeper one.
#guard runMain ["var c = True", "var x = 1 if c", "else 2", "print(x)"] == some (.finished ["1"])
#guard runMain ["var c = True", "var x = 1", "    if c", "    else 2", "print(x)"] == some (.finished ["1"])
#guard misread ["var c = True", "var x = 1 if c", "print(x)"]
#guard misread ["var c = True", "var x = 1", "    if c else 2", "    print(x)"]
#guard misread ["var x = 1 if else 2", "print(x)"]

-- The type of the arms.
#guard runMain ["var c = False", "var x: Float64 = 1 if c else 2.5", "print(x)"] ==
  some (.finished ["2.5"])
#guard runMain ["var c = False", "var x: Float64 = 1 if c else 2", "print(x)"] ==
  some (.finished ["2.0"])
#guard (rejection ["var c = False", "var x: Float64 = 1 if c else 1", "print(x)"]) matches
  some (.typeMismatch ..)
#guard (rejection ["var c = False", "var x = 1 if c else 2.5", "print(x)"]) matches
  some (.typeMismatch ..)
#guard runMain ["var c = False", "var o: Optional[Int] = 1 if c else None", "print(o is None)"] ==
  some (.finished ["True"])

-- Two variables of one type: a reference to either, which copies nothing
-- until an owner takes it, and which may be changed.
#guard runMain ["var c = True", "var x = T(1)", "var y = T(2)", "use(x if c else y)", "print(\"end\")"] ==
  some (.finished ["use 1", "del 2", "del 1", "end"])
#guard runMain ["var c = False", "var x = 1", "var y = 2", "(x if c else y) = 5", "print(x, y)"] ==
  some (.finished ["1 5"])
#guard runMain ["var c = True", "var x = 1", "var y = 2", "(x if c else y) += 5", "print(x, y)"] ==
  some (.finished ["6 2"])

-- Another arm makes a value: a place is copied, or moved at its last use,
-- and the value of a call is moved once.
#guard runMain ["var c = True", "var x = T(1)", "use(x if c else T(2))", "print(x.n)"] ==
  some (.finished ["copy 1", "use 101", "del 101", "1", "del 1"])
#guard runMain ["var c = True", "use(T(1) if c else T(2))"] ==
  some (.finished ["move 1", "use 1", "del 1"])
#guard (rejection ["var c = True", "var x = 1", "(x if c else 2) = 5", "print(x)"]) matches
  some (.immutablePlace ..)

-- In the head of a block, and in the right operand of `or`.
#guard runMain ["var n = 0", "while n < (2 if yes(True) else 0):", "    n += 1", "print(n)"] ==
  some (.finished ["test", "test", "test", "2"])
#guard runMain ["print(True or (True if yes(True) else False))"] == some (.finished ["True"])

end MojoGrimoireTest.Parse.Conditional
