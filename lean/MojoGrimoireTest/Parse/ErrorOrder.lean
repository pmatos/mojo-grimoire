import MojoGrimoire.Parse.Subset

/-!
Tests of the order of syntax errors (#1035). The pinned compiler reports a
line at file scope that starts no declaration, and a declaration with no
bindable name, an unterminated string and an unexpected character before an
error of a signature, of a struct's member or of a body, even one earlier in
the file. It reports those, and a dedent to no enclosing indentation, in the
order of the file. The model gives a syntax error at the same line, which the driver
reports with exit 3; the probed programs and the pin's first errors are
listed in `docs/decisions/conformance-parse-order.md`.
-/

namespace MojoGrimoireTest.Parse.ErrorOrder

open MojoGrimoire.Core MojoGrimoire.Parse

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- Whether the program whose lines are `ls` is a syntax error at the line
`n`. -/
private def syntaxAt (ls : List String) (n : Nat) : Bool :=
  match readLines ls with
  | .error (.syntax e) => e.line == n
  | _ => false

/-- A `main` that prints `1`. -/
private def main1 : List String := ["def main():", "    print(1)"]

/-- A function with a syntax error in its body, at line 2. -/
private def bad : List String := ["def g():", "    print(1 +)", ""]

-- The issue's programs: a later line at file scope comes first, and errors
-- in bodies keep the order of the file.
#guard syntaxAt (main1 ++ ["", "def f():", "    \"\"\"Doc.\"\"\"", "", "def g():", "    print(",
  "    1 +)", "", "x"]) 11
#guard match readLines ["def f():", "    \"\"\"Doc.\"\"\"", "", "def main():", "    print(1;", ""] with
  | .error (.syntax e) =>
    e == ⟨2, "body must not be empty; use 'pass' or check that the lines below are indented"⟩
  | _ => false

-- A file-scope line comes before an error in an earlier body, signature or
-- struct member.
#guard ["x", "\"\"\"t\"\"\"", "var x = 1", "alias N = 3", "return", "; pass", "(1)",
    "comptime assert True", "pass; print(2)"].all fun s =>
  syntaxAt (bad ++ [s] ++ main1) 4
#guard ["if x:", "while x:", "class C:", "comptime if True:", "comptime for i in range(1):",
    "comptime while False:"].all fun s =>
  syntaxAt (bad ++ [s, "    pass"] ++ main1) 4
#guard syntaxAt (["def h(x):", "    pass", "", "x"] ++ main1) 4
#guard syntaxAt (["struct S:", "    def f(self)", "        pass", "", "x"] ++ main1) 5
#guard syntaxAt (["struct S:", "    1 + 2", "", "x"] ++ main1) 4

-- So does a declaration with no bindable name, in the order of the file
-- with the other lines at file scope.
#guard ["def ():", "def _():", "def fn():", "def class():", "struct _:", "struct :",
    "struct class:", "trait _:", "trait :", "trait class:"].all fun s => syntaxAt (bad ++ [s, "    pass"] ++ main1) 4
#guard syntaxAt (["x", "def ():", "    pass"] ++ main1) 1
#guard syntaxAt (["def ():", "    pass", "x"] ++ main1) 1

-- A declaration with a name, a `comptime` constant, a decorator, `from`
-- and a bare `pass`, `break`, `continue` or `...` leave the earlier error
-- first.
#guard ["comptime N = 3", "trait T:", "async def a():", "__extension S:", "__enum E:",
    "def h(x):", "def h()", "fn h():"].all fun s =>
  syntaxAt (bad ++ [s, "    pass"] ++ main1) 2
#guard ["comptime N = 3", "from os import abort", "pass", "...", "break", "continue",
    "break; pass"].all fun s => syntaxAt (bad ++ [s] ++ main1) 2
#guard syntaxAt (bad ++ ["@foo", "def h():", "    pass"] ++ main1) 2
#guard syntaxAt (bad ++ ["struct S:", "    var x"] ++ main1) 2
#guard syntaxAt (bad ++ ["struct S:", "    1 + 2"] ++ main1) 2
#guard syntaxAt (bad ++ ["def h():", "    \"\"\"Doc.\"\"\""] ++ main1) 2

-- An indented line after `from` or a bare `pass`, which open no block, is
-- a line at file scope. One after a declaration on one line is not.
#guard ["from os import abort", "pass", "...", "break", "continue"].all fun s =>
  syntaxAt (bad ++ [s, "    x"] ++ main1) 5
#guard ["def h(): pass", "struct S: pass", "comptime N = 3", "trait T: pass"].all fun s =>
  syntaxAt (bad ++ [s, "    pass"] ++ main1) 2

-- A statement at column zero after a `def`, a line after the module's
-- docstring, and an indented first line are lines at file scope.
#guard syntaxAt (bad ++ ["def h():", "print(1)"] ++ main1) 5
#guard syntaxAt (["\"\"\"m\"\"\"", "x"] ++ main1) 2
#guard syntaxAt (["  y", "x"] ++ main1) 1

-- A string with no closing quote and an unexpected character are errors of
-- the file too, in order with the lines at file scope.
#guard ["    print(\"a)", "    print($)", "    \"\"\"abc"].all fun s =>
  syntaxAt (["x", "def f():", s] ++ main1) 1
#guard ["    print(\"a)", "    print($)", "    \"\"\"abc"].all fun s =>
  syntaxAt (bad ++ ["def f():", s] ++ main1) 5
#guard syntaxAt (["def f():", "    print($)", "x"] ++ main1) 2

/-- A body with a dedent to no enclosing indentation, at line 3. -/
private def misindented : List String := ["def h():", "        print(1)", "    print(2)"]

-- A dedent to no enclosing indentation keeps the order of the file among
-- the errors of the declarations, and yields to every error of the file.
#guard syntaxAt (bad ++ misindented ++ main1) 2
#guard syntaxAt (misindented ++ main1) 3
#guard syntaxAt (misindented ++ [""] ++ bad ++ main1) 3
#guard syntaxAt (misindented ++ ["x"] ++ main1) 4
#guard syntaxAt (["def h():", "        print(1)", "    y", "x"] ++ main1) 4
#guard syntaxAt (misindented ++ ["", "def g():", "    print(\"a)"] ++ main1) 6

end MojoGrimoireTest.Parse.ErrorOrder
