import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of a function's or a struct's body that holds only its docstring
(#980). The pinned compiler rejects such a body with "body must not be
empty", at the docstring's last line, when any token follows it in the
file, and accepts it at the end of the file, after which only blank
lines, whitespace and comments may stand. Any string literal alone on its
line counts, on lines of their own or on the line of the `:`. The model
gives a syntax error at that line, which the driver reports with exit 3;
the first errors are listed in
`docs/decisions/conformance-parse-rejections.md`.
-/

namespace MojoGrimoireTest.Parse.DocstringBodies

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match readLines ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- Whether the program whose lines are `ls` is a syntax error at the line
`n` with the compiler's first error for an empty body. -/
private def empty (ls : List String) (n : Nat) : Bool :=
  match readLines ls with
  | .error (.syntax e) =>
    e == ⟨n, "body must not be empty; use 'pass' or check that the lines below are indented"⟩
  | _ => false

/-- Whether the program whose lines are `ls` is a syntax error at the line
`n`. -/
private def syntaxAt (ls : List String) (n : Nat) : Bool :=
  match readLines ls with
  | .error (.syntax e) => e.line == n
  | _ => false

/-- A `main` that calls `f` and prints `1`. -/
private def callF : List String := ["def main():", "    f()", "    print(1)"]

/-- A `main` that prints `1`. -/
private def printOne : List String := ["def main():", "    print(1)"]

-- A function's body that holds only its docstring, before another
-- declaration: on lines of its own, on the line of the `:`, with a
-- result, followed by a comment, over two lines, and single-quoted.
#guard empty (["def f():", "    \"\"\"Doc.\"\"\"", ""] ++ callF) 2
#guard empty (["def f(): \"\"\"Doc.\"\"\"", ""] ++ callF) 1
#guard empty (["def f(): \"Doc.\""] ++ callF) 1
#guard empty (["def f() -> Int:", "    \"\"\"Doc.\"\"\"", ""] ++ printOne) 2
#guard empty (["def f() raises -> Int:", "    \"\"\"Doc.\"\"\"", ""] ++ printOne) 2
#guard empty (["def f():", "    \"\"\"Doc.\"\"\"", "    # c", ""] ++ callF) 2
#guard empty (["def f():", "    \"\"\"Doc.\"\"\"  # c", ""] ++ callF) 2
#guard empty (["def f():", "    \"\"\"Doc", "    more.\"\"\"", ""] ++ callF) 3
#guard empty (["def f():", "    \"Doc.\"", ""] ++ printOne) 2
#guard empty ["def main():", "    \"\"\"Doc.\"\"\"", "", "def g():", "    print(2)"] 2
#guard empty (["def g():", "    \"\"\"Doc.\"\"\"", "", "def f():", "    \"\"\"Doc.\"\"\"", ""] ++
  printOne) 2
#guard empty (["def f():", "    \"\"\"Doc.\"\"\"", "", "@fieldwise_init", "struct S:",
  "    var x: Int"] ++ printOne) 2
-- A method's, before another member or declaration, and an initializer's.
#guard empty (["struct S:", "    var x: Int", "    def f(self):", "        \"\"\"Doc.\"\"\"", ""] ++
  printOne) 4
#guard empty (printOne ++ ["", "struct S:", "    def f(self):", "        \"\"\"Doc.\"\"\"",
  "    var x: Int"]) 6
#guard empty (["struct S:", "    def f(self): \"\"\"Doc.\"\"\"", "    var x: Int"] ++ printOne) 2
#guard empty (["struct S:", "    def __init__(out self):", "        \"\"\"Doc.\"\"\"",
  "    var x: Int"] ++ printOne) 3
-- A struct's, before another declaration, and a `;` that starts the line
-- after a docstring on the line of the `:`, where a member starts.
#guard empty (["struct S:", "    \"\"\"Doc.\"\"\"", "struct T:", "    pass"] ++ printOne) 2
#guard empty (["struct S:", "    \"Doc.\""] ++ printOne) 2
#guard syntaxAt (printOne ++ ["", "struct S: \"\"\"Doc.\"\"\"", "    ; var x: Int"]) 5

-- At the end of the file, after blank lines, whitespace or a comment,
-- with and without a final newline, the body is accepted.
#guard runLines (callF ++ ["", "def f():", "    \"\"\"Doc.\"\"\""]) == some (.finished ["1"])
#guard runLines (callF ++ ["", "def f():", "    \"\"\"Doc.\"\"\"", ""]) == some (.finished ["1"])
#guard runLines (callF ++ ["", "def f():", "    \"\"\"Doc.\"\"\"", "", "", ""]) ==
  some (.finished ["1"])
#guard runLines (callF ++ ["", "def f():", "    \"\"\"Doc.\"\"\"", "# c"]) == some (.finished ["1"])
#guard runLines (callF ++ ["", "def f():", "    \"\"\"Doc.\"\"\"  # c"]) == some (.finished ["1"])
#guard runLines (callF ++ ["", "def f():", "    \"\"\"Doc.\"\"\"", "    ", "\t", ""]) ==
  some (.finished ["1"])
#guard runLines (callF ++ ["", "def f(): \"\"\"Doc.\"\"\""]) == some (.finished ["1"])
#guard runLines (callF ++ ["", "def f(): \"Doc.\"", ""]) == some (.finished ["1"])
#guard runLines (callF ++ ["", "def f():", "    \"\"\"Doc", "    more.\"\"\"", ""]) ==
  some (.finished ["1"])
#guard runLines (callF ++ ["", "def f():", "    \"Doc.\""]) == some (.finished ["1"])
#guard runLines ["def main():", "    \"\"\"Doc.\"\"\""] == some (.finished [])
#guard runLines ["def main(): \"\"\"Doc.\"\"\"", ""] == some (.finished [])
-- A method's, last in a struct at the end of the file.
#guard runLines (printOne ++ ["", "struct S:", "    def f(self):", "        \"\"\"Doc.\"\"\"",
  "    # c"]) == some (.finished ["1"])
#guard runLines (printOne ++ ["", "struct S:", "    def f(self): \"\"\"Doc.\"\"\""]) ==
  some (.finished ["1"])
#guard runLines (printOne ++ ["", "struct S:", "    var x: Int", "    def __del__(deinit self):",
  "        \"\"\"Doc.\"\"\""]) == some (.finished ["1"])
-- A struct's, at the end of the file, on lines of its own or on the line
-- of the `:`.
#guard runLines (printOne ++ ["", "struct S:", "    \"\"\"Doc.\"\"\"", ""]) == some (.finished ["1"])
#guard runLines (printOne ++ ["", "struct S:", "    \"\"\"Doc.\"\"\""]) == some (.finished ["1"])
#guard runLines (printOne ++ ["", "struct S:", "    \"\"\"Doc.\"\"\"", "", "# c", ""]) ==
  some (.finished ["1"])
#guard runLines (printOne ++ ["", "struct S:", "    \"\"\"Doc", "    more.\"\"\""]) ==
  some (.finished ["1"])
#guard runLines (printOne ++ ["", "struct S:", "    \"Doc.\""]) == some (.finished ["1"])
#guard runLines (printOne ++ ["", "struct S: \"\"\"Doc.\"\"\""]) == some (.finished ["1"])
#guard runLines (printOne ++ ["", "struct S: \"\"\"Doc.\"\"\"  # c", "", ""]) ==
  some (.finished ["1"])

end MojoGrimoireTest.Parse.DocstringBodies
