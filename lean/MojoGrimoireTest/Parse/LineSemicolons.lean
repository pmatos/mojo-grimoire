import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of a `;` that starts a line (#906). The pinned compiler takes it as
the end of the simple statement on the line before, and reads the simple
statements after it as part of that statement's line, when it stands
further right than the innermost `if`, `def` or `struct` around the
statement; a `while` does not count, and the line changes no indentation.
Elsewhere, and after a `;` that already ended a statement or after a
docstring, it is a `;` where a statement starts, "unexpected token in
expression". The model gives a syntax error at that line, which the
driver reports with exit 3; the first errors are listed in
`docs/decisions/conformance-parse-rejections.md`.
-/

namespace MojoGrimoireTest.Parse.LineSemicolons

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
`n`. -/
private def syntaxAt (ls : List String) (n : Nat) : Bool :=
  match readLines ls with
  | .error (.syntax e) => e.line == n
  | _ => false

/-- Whether the program whose lines are `ls` is a syntax error at the line
`n` with the message `m`. -/
private def syntaxErr (ls : List String) (n : Nat) (m : String) : Bool :=
  match readLines ls with
  | .error (.syntax e) => e == ⟨n, m⟩
  | _ => false

/-- Whether the program whose lines are `ls` is outside the subset as the
construct `m`, at the line `n`. -/
private def outside (ls : List String) (n : Nat) (m : String) : Bool :=
  match readLines ls with
  | .error e => e == .outside ⟨n, m⟩
  | .ok _ => false

/-- `main`, on line 1, whose body is `body`, from line 2. -/
private def inMain (body : List String) : List String :=
  "def main():" :: body.map ("    " ++ ·)

-- After a simple statement: alone, before statements, twice, after blank
-- and comment lines, deeper or shallower than the block, at the end of
-- the file.
#guard runLines (inMain ["print(1)", ";", "print(2)"]) == some (.finished ["1", "2"])
#guard runLines (inMain ["print(1)", "; print(2)"]) == some (.finished ["1", "2"])
#guard runLines (inMain ["print(0)", "; print(2)", "; print(3)"]) ==
  some (.finished ["0", "2", "3"])
#guard runLines (inMain ["print(1)", "", "# c", "; print(2)  # d"]) ==
  some (.finished ["1", "2"])
#guard runLines (inMain ["print(1)", "    ; print(2)", "  ; print(3)", "print(4)"]) ==
  some (.finished ["1", "2", "3", "4"])
#guard runLines ["def main():", "    print(1)", "  ; print(2)", "    print(3)"] ==
  some (.finished ["1", "2", "3"])
#guard runLines (inMain ["print(1)", "; print(2); print(3);", "print(4)"]) ==
  some (.finished ["1", "2", "3", "4"])
#guard runLines (inMain ["var x = 1", "x = 2", "; x += 1", "; var y = x", "print(y)"]) ==
  some (.finished ["3"])
#guard runLines (inMain ["pass", "; print(2)"]) == some (.finished ["2"])
#guard runLines (inMain ["print(1)", ";"]) == some (.finished ["1"])
#guard runLines ["def main(): print(1)", "    ; print(2)"] == some (.finished ["1", "2"])
-- `return` with no value, and the dead code after it.
#guard runLines ["def f():", "    print(1)", "    return", "    ; print(2)", "def main():",
  "    f()"] == some (.finished ["1"])
-- A `while` does not count: the `;` joins the loop's body at the
-- `while`'s column, and left of it up to the `def` or `if` around it.
#guard runLines (inMain ["var i = 0", "while i < 3: i += 1", "; print(i)"]) ==
  some (.finished ["1", "2", "3"])
#guard runLines (inMain ["var i = 0", "while i < 2:", "    i += 1", "; print(i)",
  "    print(7)", "print(9)"]) == some (.finished ["1", "7", "2", "7", "9"])
#guard runLines (inMain ["var i = 0", "while i < 1:", "    while i < 1:", "        i += 1",
  "; print(9)", "print(3)"]) == some (.finished ["9", "3"])
#guard runLines (inMain ["var i = 0", "if True:", "    while i < 2:", "        i += 1",
  "  ; print(i)", "print(9)"]) == some (.finished ["1", "2", "9"])
#guard runLines (inMain ["var i = 0", "while i < 2:", "    if i == 5:", "        print(5)",
  "    i += 1", "; print(i)", "print(9)"]) == some (.finished ["1", "2", "9"])
-- Right of an `if`, the `;` joins the innermost block's line: of the
-- `if`, an `elif` or an `else`, on the line of the `:` or on lines of their
-- own.
#guard runLines (inMain ["if False: print(1)", "    ; print(2)", "print(3)"]) ==
  some (.finished ["3"])
#guard runLines (inMain ["if False:", "    print(1)", "  ; print(2)", "    print(4)",
  "print(3)"]) == some (.finished ["3"])
#guard runLines (inMain ["var x = 1", "if x == 1:", "    print(1)", "    ; print(5)"]) ==
  some (.finished ["1", "5"])
#guard runLines (inMain ["var x = 1", "if x == 1: print(1)", "elif x == 2: print(2)",
  "    ; print(9)", "print(3)"]) == some (.finished ["1", "3"])
#guard runLines (inMain ["var x = 1", "if x == 1: print(1)", "else: print(2)",
  "    ; print(9)", "print(3)"]) == some (.finished ["1", "3"])
#guard runLines (inMain ["var x = 1", "if x == 1: print(1)", "    ; print(2)",
  "else: print(3)", "print(4)"]) == some (.finished ["1", "2", "4"])
#guard runLines (inMain ["if True:", "    print(1)", "else:", "    print(2)",
  "  ; print(5)", "print(3)"]) == some (.finished ["1", "3"])
-- In a method, and among a struct's fields, right of the `def` or the
-- `struct`.
#guard runLines ["@fieldwise_init", "struct S(Copyable):", "    def f(self):",
  "        print(1)", "        ; print(2)", "def main():", "    var s = S()", "    s.f()"] ==
  some (.finished ["1", "2"])
#guard runLines ["@fieldwise_init", "struct S(Copyable):", "    var x: Int", "  ; var y: Int",
  "    ; pass", "def main():", "    var s = S(1, 2)", "    print(s.y)"] ==
  some (.finished ["2"])
-- A string literal alone on its line, but a function's docstring, takes
-- a `;` that starts the next line, as any simple statement does.
#guard runLines (inMain ["print(1)", "\"s\"", "; print(2)"]) == some (.finished ["1", "2"])
#guard runLines (inMain ["\"\"\"a\"\"\"", "\"\"\"b\"\"\"", "; print(2)"]) ==
  some (.finished ["2"])
#guard runLines (inMain ["if True:", "    \"\"\"In if.\"\"\"", "    ; print(2)", "print(3)"]) ==
  some (.finished ["2", "3"])
-- Each statement is recorded at its line.
#guard outside (inMain ["print(1)", "; print(2)", "; var s = String(1).resize(2)"]) 4 (outsideStringMember "resize")

-- At or left of the innermost `if`, `def` or `struct`, after a `;` that
-- ended the statement before, as a block's first line, and after a
-- docstring, the `;` is where a statement starts.
#guard syntaxAt (inMain ["var x = 1", "if x == 1: print(1)", "; print(2)"]) 4
#guard syntaxAt (inMain ["var x = 1", "if x == 1:", "    x = 2", "else:", "    x = 3",
  "; print(x)"]) 7
#guard syntaxAt (inMain ["var x = 1", "if x == 1:", "    print(1)", "elif x == 2:",
  "    print(2)", "; print(3)"]) 7
#guard syntaxAt (inMain ["var x = 1", "if x == 1:", "    if x == 1:", "        print(1)",
  "    ; print(5)"]) 6
#guard syntaxAt ["def main():", "    if False:", "        print(1)", "  ; print(2)",
  "    print(3)"] 4
#guard syntaxAt (inMain ["var i = 0", "while i < 1:", "    i += 1", "    if True:",
  "        print(1)", "  ; print(2)", "print(3)"]) 7
#guard syntaxAt ["def main():", "    print(1)", ";"] 3
#guard syntaxAt ["struct S:", "    def f(self):", "        print(1)", "    ; print(2)",
  "def main():", "    print(1)"] 4
#guard syntaxAt ["struct S:", "    def f(self):", "        print(1)", "  ; print(2)",
  "def main():", "    print(1)"] 4
#guard syntaxAt ["struct S:", "    var x: Int", "; var y: Int", "def main():", "    print(1)"] 3
#guard syntaxAt (inMain [";", "print(1)"]) 2
#guard syntaxAt (inMain ["print(1);", ";"]) 3
#guard syntaxAt (inMain ["print(1)", ";", "; print(2)"]) 4
#guard syntaxAt (inMain ["print(1)", ";;"]) 3
#guard syntaxAt (inMain ["\"\"\"Doc.\"\"\"", "; print(2)"]) 3
#guard syntaxAt ["def main(): \"\"\"Doc.\"\"\"", "    ; print(2)"] 2
#guard syntaxAt ["struct S:", "    \"\"\"Doc.\"\"\"", "    ; var x: Int", "def main():",
  "    print(1)"] 3
-- A line deeper than the block after the `;` line is still an indentation
-- error, and so is a deeper line after a one-line `if` (#930).
#guard syntaxAt (inMain ["print(1)", "; print(2)", "    print(3)"]) 4
#guard syntaxAt (inMain ["if True: print(1)", "    print(2)", "print(3)"]) 3
-- A compound statement after the `;` must be on its own line.
#guard syntaxErr (inMain ["print(1)", "; if True: print(2)"]) 3
  "'if' statement must be on its own line"
#guard syntaxErr (inMain ["print(1)", "; while False: pass"]) 3
  "'while' statement must be on its own line"
#guard syntaxErr ["struct S:", "    var x: Int", "    ; def f(self): pass", "def main():",
  "    print(1)"] 3 "'def' statement must be on its own line"

end MojoGrimoireTest.Parse.LineSemicolons
