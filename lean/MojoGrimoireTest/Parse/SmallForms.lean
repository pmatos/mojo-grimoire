import MojoGrimoire.Driver.Main
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of small forms of the syntax (#1819): raw strings, docstrings of files,
`...`, `assert`, types without parameters, `x := e` and `ref x: T = e`. Each
expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/small-forms/` records it.
-/

namespace MojoGrimoireTest.Parse.SmallForms

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `T` prints its copies and its death. -/
private def pre : List String :=
  ["struct T(ImplicitlyCopyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 100", "        print(\"copy\", self.n)",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)",
   "def e(x: Int) -> Int:", "    print(\"e\", x)", "    return x"]

/-- The source of `pre` and a `main` whose body is `body`. -/
private def source (body : List String) : String :=
  "\n".intercalate (pre ++ "def main():" :: body.map ("    " ++ ·)) ++ "\n"

/-- Parses and runs the text; a syntax error gives `none`. -/
private def runText (text : String) : Option Outcome :=
  match parse text with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- Runs the program of `body`. -/
private def runMain (body : List String) : Option Outcome := runText (source body)

/-- The class of the error that the checker gives for the program of `body`, if
any. -/
private def rejected (body : List String) : Option String :=
  match parse (source body) with
  | .ok prog => match checkProgram prog with
    | .error r => some (MojoGrimoire.Driver.CheckError.className r.error)
    | .ok () => none
  | .error _ => none

/-- Whether the program of `body` is the same once printed and read again. -/
private def printsBack (body : List String) : Bool :=
  match parseRaw (source body) with
  | .ok prog => match parseRaw prog.print with
    | .ok again => again.print == prog.print
    | .error _ => false
  | .error _ => false

-- A backslash in a raw string is text, and `r` alone is a name.
#guard runMain ["var r = \"x\"", "print(r, r\"a\\nb\", R'c\\\\d', r\"\\\"\")"] ==
  some (.finished ["x a\\nb c\\\\d \\\""])

-- A docstring of the file, and `...` where a statement or a member stands.
#guard runText "\"\"\"Doc.\"\"\"\nstruct S:\n    ...\ndef f(): ...\ndef main():\n    ...\n    f()\n    print(1)\n" ==
  some (.finished ["1"])

-- `assert` evaluates its operands and never fails.
#guard runMain ["assert e(1) == 2, \"no\"", "assert False", "print(\"end\")"] == some (.finished ["e 1", "end"])
#guard rejected ["assert 1"] == some "noMatchingInit"

-- The initial value gives a bare type its parameters.
#guard runMain ["var xs: List = [1, 2]", "xs.append(3)", "var b: Array[Int, 2] = [4, 5]",
    "var a: Array[...] = b^", "print(len(xs), a[1])"] == some (.finished ["3 5"])
#guard rejected ["var xs: List = 3"] == some "typeMismatch"
#guard rejected ["var xs: List = []"] == some "noMatchingInit"
-- A variable may still have the name of such a type.
#guard runMain ["var Array = 7", "var List = 8", "print(Array, List)"] == some (.finished ["7 8"])

-- The value of an assignment is the place, or for an `Int` what was assigned.
#guard runMain ["var a = 1", "print((a := e(3)) + a, (a := 5) + (a := 6), a)"] == some (.finished ["e 3", "6 11 6"])
#guard runMain ["var s = T(3)", "var u = T(4)", "print((s := u).n)", "print(s.n)"] ==
  some (.finished ["del 3", "4", "4", "del 4"])
#guard runMain ["var xs = [1, 2]", "print((xs[e(1)] := e(9)), xs[1])"] == some (.finished ["e 1", "e 9", "9 9"])
#guard rejected ["print(b := 3)"] == some "unknownVariable"

-- An assignment runs only in the arm that is chosen.
#guard runMain ["var c = 2", "var s = T(3)", "var u = T(4)", "print((s if c > 3 else (s := u)).n)", "print(s.n)"] ==
  some (.finished ["del 3", "4", "4", "del 4"])
#guard runMain ["var c = 2", "var s = T(3)", "print(((s := T(7)) if c > 5 else T(1)).n)", "print(s.n)"] ==
  some (.finished ["1", "del 1", "3", "del 3"])

-- A `ref` with a type takes a value of exactly that type.
#guard runMain ["var a = 1", "ref r: Int = a", "r += 1", "print(a)"] == some (.finished ["2"])
#guard rejected ["var a = 1", "ref r: Float64 = a", "print(r)"] == some "typeMismatch"
#guard rejected ["ref r: Float64 = 1", "print(r)"] == some "escapingReference"

-- What is printed reads back as the same program.
#guard printsBack ["assert True, \"m\"", "var xs: List = [1]", "var a = 1", "a := 2",
  "print((a := 3) if a > 1 else (a := 4), r\"\\d\")", "ref r: Int = a", "print(r)"]

end MojoGrimoireTest.Parse.SmallForms
