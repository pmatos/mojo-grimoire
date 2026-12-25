import MojoGrimoire.Parse.Infer
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of the decorators that restrict a declaration (#1819):
`@always_inline("builtin")`, whose calls the compiler evaluates itself,
`@unavailable`, `@stable`, and `@align` with a number that it computes. Each
expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/builtin-inline/` and `tests/sweep/decorator-arguments/` record it.
-/

namespace MojoGrimoireTest.Check.Evaluated

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What the program of the lines `ls` prints or the error that rejects it. -/
private def verdict (ls : List String) : Except (Option CheckError) Outcome :=
  match parseSubset ("\n".intercalate ls ++ "\n") with
  | .error (.rejected r) => .error (some r.error)
  | .error _ => .error none
  | .ok prog => match checkProgram prog with
    | .error r => .error (some r.error)
    | .ok () => .ok (run prog 100000)

/-- Whether the program of the lines `ls` prints `out`. -/
private def prints (ls out : List String) : Bool :=
  match verdict ls with
  | .ok o => o == .finished out
  | _ => false

/-- The error that rejects the program of the lines `ls`. -/
private def rejection (ls : List String) : Option CheckError :=
  match verdict ls with
  | .error e => e
  | _ => none

/-- A program that prints `f1(3)`, whose function has the lines `body` and is
evaluated by the compiler. -/
private def evaluated (body : List String) (param := "n: Int") : List String :=
  ["@always_inline(\"builtin\")", "def f1(" ++ param ++ ") -> Int:"] ++ body.map ("    " ++ ·) ++
    ["def main():", "    print(f1(3))"]

-- Variables, assignments, arithmetic, comparisons and conditional expressions.
#guard prints (evaluated ["return n + 1"]) ["4"]
#guard prints (evaluated ["var a = n * 2", "a = a - 1", "return a if n < 5 else 0"]) ["5"]
-- What follows a `return` doesn't count.
#guard prints (evaluated ["return n", "print(n)"]) ["3"]
-- No loop, written `if`, `+=`, `print` or parameter that the function owns.
#guard [["if n > 1:", "    return 1", "return n"], ["var a = n", "a += 1", "return a"],
    ["print(n)", "return n"], ["for i in range(n):", "    pass", "return n"]].all fun b =>
  rejection (evaluated b) matches some (.invalidDecorator _)
#guard rejection (evaluated ["return n"] "var n: Int") matches some (.invalidDecorator _)
-- The body's own errors come first.
#guard rejection (evaluated ["print(n)", "return x"]) matches some (.unknownVariable _)
-- It calls only functions that are the same, and not itself.
#guard rejection (["def f2(n: Int) -> Int:", "    return n"] ++ evaluated ["return f2(n)"])
  matches some (.invalidDecorator _)
#guard prints (["@always_inline(\"builtin\")", "def f2(n: Int) -> Int:", "    return n * n"] ++
  evaluated ["return f2(n) + 1"]) ["10"]
#guard rejection (evaluated ["return f1(n - 1)"]) matches some (.inlinedRecursion _)

/-- A program whose function `f1`, with the decorators `ds`, does nothing, and
whose `main` has the lines `body`. -/
private def unavailable (ds body : List String) (f1 := "    ...") : List String :=
  ds ++ ["def f1(n: Int):", f1, "def main():"] ++ body.map ("    " ++ ·)

-- An unavailable function may stand in a program, but nothing may use it.
#guard prints (unavailable ["@unavailable(\"a\")"] ["print(1)"]) ["1"]
#guard [["f1(1)"], ["var f = f1"], ["if False:", "    f1(1)"], ["return", "f1(1)"]].all fun b =>
  rejection (unavailable ["@unavailable(\"a\")"] b) matches some (.unavailableFunction _)
-- Its arguments are checked first.
#guard rejection (unavailable ["@unavailable(\"a\")"] ["f1(\"a\")"]) matches some (.typeMismatch ..)
-- It has no body, and its decorator goes with no other of its kind.
#guard rejection (unavailable ["@unavailable(\"a\")"] ["print(1)"] "    pass") matches some (.invalidDecorator _)
#guard [["@unavailable"], ["@unavailable(\"a\")", "@deprecated(\"b\")"], ["@unavailable(\"a\")", "@stable"]].all
  fun ds => rejection (unavailable ds ["print(1)"]) matches some (.invalidDecorator _)

-- `@stable` has no effect, and takes a version or nothing.
#guard [["@stable"], ["@stable(since=\"1.0\")"]].all fun ds =>
  prints (unavailable ds ["f1(1)", "print(1)"] "    pass") ["1"]
#guard ["since=1", "recursive=True"].all fun a =>
  rejection (unavailable ["@stable(" ++ a ++ ")"] ["print(1)"] "    pass") matches some (.invalidDecorator _)

/-- A program with a struct whose alignment is `a`. -/
private def aligned (a : String) : List String :=
  ["comptime k = 4", "@align(" ++ a ++ ")", "struct S1:", "    var n: Int", "def main():", "    print(1)"]

-- An alignment is computed, and is a power of two up to 2 ^ 29.
#guard ["8", "k", "k * 2", "1 << 29"].all fun a => prints (aligned a) ["1"]
#guard ["3", "k - 1", "1 << 30"].all fun a => rejection (aligned a) matches some (.invalidDecorator _)
#guard rejection (aligned "x") matches some (.unknownVariable _)

/-- Whether the program of the lines `ls` prints as those lines, and comes
back from its text. -/
private def printsAs (ls : List String) : Bool :=
  match parseRaw ("\n".intercalate ls) with
  | .ok p => p.print == "\n".intercalate ls ++ "\n" && p.roundTrips
  | .error _ => false

#guard printsAs ["@always_inline(\"builtin\")", "def f1(n: Int) -> Int:", "    return n + 1", "",
  "@stable(since=\"1.0\")", "def f2():", "    pass", "", "@unavailable(\"a\")", "def f3():", "    ...", "",
  "def main():", "    f2()"]

end MojoGrimoireTest.Check.Evaluated
