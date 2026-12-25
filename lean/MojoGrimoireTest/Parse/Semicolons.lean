import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of `;` between simple statements on one line (#780). The pinned
compiler reads `simple_stmt (';' simple_stmt)* [';']` on a line, in a
block on its own lines, on the line of a block's `:`, in a one-line
function and among a struct's fields. It fails to parse a `;` where a
statement starts, `;;`, `return;`, a `;` right after a block's `:` and a
compound statement after a `;`. The model gives a syntax error at that
line, which the driver reports with exit 3; the first errors are listed in
`docs/decisions/conformance-parse-rejections.md`.
-/

namespace MojoGrimoireTest.Parse.Semicolons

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

-- Simple statements that `;` joins, with and without a `;` at the end.
#guard runLines (inMain ["print(1);"]) == some (.finished ["1"])
#guard runLines (inMain ["var x = 1; var y = 2; print(x + y);"]) == some (.finished ["3"])
#guard runLines (inMain ["var x = 0", "x = 1; print(x)"]) == some (.finished ["1"])
#guard runLines (inMain ["var x = 5", "x -= 1; x *= 2; x += 3; print(x)"]) ==
  some (.finished ["11"])
#guard runLines (inMain ["var x: Int; x = 3; print(x)"]) == some (.finished ["3"])
#guard runLines (inMain ["_ = 5; var _ = 6; pass; pass; print(7)"]) == some (.finished ["7"])
#guard runLines (inMain ["var x = 4", "ref r = x; print(r)"]) == some (.finished ["4"])
#guard runLines (inMain ["var a = [1, 2]; print(len(a));print(a[1])"]) ==
  some (.finished ["2", "2"])
#guard runLines (inMain ["print(1) ; print(2) ;  # done"]) == some (.finished ["1", "2"])
#guard runLines (inMain ["print(\"a;b\"); print(2)"]) == some (.finished ["a;b", "2"])
-- On the line of a block's `:`, in each branch of an `if` and in a loop.
#guard runLines (inMain ["var x = 1",
  "if x == 1: print(1); print(2)", "else: print(3); print(4)",
  "if x == 2: print(5); print(6)", "elif x == 1: print(7); print(8);", "else: print(9);"]) ==
  some (.finished ["1", "2", "7", "8"])
#guard runLines (inMain ["var i = 0", "while i < 3: i += 1; print(i)"]) ==
  some (.finished ["1", "2", "3"])
#guard runLines (inMain ["var i = 0", "while i < 3:", "    i += 1; print(i)"]) ==
  some (.finished ["1", "2", "3"])
#guard runLines (inMain ["if True: pass;", "print(2)"]) == some (.finished ["2"])
-- A one-line function, and the dead code after `return`.
#guard runLines ["def f() -> Int: return 1;", "def g() -> Int: var y = 2; return y",
  "def main(): print(f()); print(g())"] == some (.finished ["1", "2"])
#guard runLines ["def f() -> Int:", "    return 3; print(9)", "def main():", "    print(f())"] ==
  some (.finished ["3"])
-- A struct's fields and `pass`, and its one-line methods.
#guard runLines ["struct S:", "    var x: Int;", "    pass; var y: Int",
  "    def __init__(out self): self.x = 1; self.y = 2;",
  "    def m(self) -> Int: return self.x + self.y;",
  "def main():", "    var s = S(); print(s.m())"] == some (.finished ["3"])
#guard runLines ["@fieldwise_init", "struct P(Copyable):", "    var a: Int; var b: Int; pass",
  "def main():", "    var p = P(1, 2); var q = p.copy(); print(q.a + q.b)"] ==
  some (.finished ["3"])

-- Each statement is recorded at its line, so that a construct outside the
-- subset after a line of several statements is reported at its own line.
#guard outside (inMain ["var x = 1; x = 2; print(x)", "if x == 2: print(1); print(2)",
  "print(3); print(4)", "var s = String(1).resize(2)"]) 5 (outsideStringMember "resize")
#guard outside (inMain ["print(1)", "print(2); var s = String(1).resize(2); print(3)"]) 3 (outsideStringMember "resize")

-- A `;` where a statement starts, alone on the first line of a block, after
-- another `;`, or after a block's `:`.
#guard syntaxAt (inMain ["; print(1)"]) 2
#guard syntaxAt (inMain [";", "print(1)"]) 2
#guard syntaxAt ["def f():", "    ;", "def main():", "    f(); print(1)"] 2
#guard syntaxAt (inMain ["var i = 0", "i += 1;; print(i)"]) 3
#guard syntaxAt (inMain ["print(1);;"]) 2
#guard syntaxAt (inMain ["print(1); ;"]) 2
#guard syntaxAt (inMain ["if True:; print(1)"]) 2
#guard syntaxAt (inMain ["if True: ; print(1)"]) 2
#guard syntaxAt (inMain ["var i = 0", "while i < 1:;", "    i += 1"]) 3
#guard syntaxAt ["def f():; pass", "def main():", "    f()"] 1
#guard syntaxAt (inMain ["var x = 1", "if x == 1:", "    print(1)", "else:; print(2)"]) 5
#guard syntaxAt (inMain ["var x = 1", "if x == 1: print(1); else: print(2)"]) 3
#guard syntaxAt (inMain ["var x = 1; elif x: print(1)"]) 2
#guard syntaxAt (inMain ["print(1; 2)"]) 2
#guard syntaxAt (inMain ["var x = [1;2]"]) 2
#guard syntaxAt ["def main(); print(1)"] 1
-- `return;` reads `;` where its value starts.
#guard syntaxAt ["def f():", "    return;", "def main():", "    f()"] 2
#guard syntaxAt ["def f():", "    return ; print(1)", "def main():", "    f()"] 2
-- A compound statement after a `;` or on the line of a block's `:`.
#guard syntaxErr (inMain ["var x = 1; if x == 1: print(x)"]) 2
  "'if' statement must be on its own line"
#guard syntaxErr (inMain ["var x = 1; while x < 3: x += 1"]) 2
  "'while' statement must be on its own line"
#guard syntaxErr (inMain ["print(1); def g(): pass"]) 2 "'def' statement must be on its own line"
#guard syntaxErr (inMain ["print(1); struct T: pass"]) 2
  "'struct' statement must be on its own line"
#guard syntaxErr (inMain ["print(1); fn g(): pass"]) 2 "'fn' statement must be on its own line"
#guard syntaxErr (inMain ["if True: fn g(): pass"]) 2 "'fn' statement must be on its own line"
#guard syntaxErr (inMain ["if True: while False: pass"]) 2
  "'while' statement must be on its own line"
#guard syntaxErr ["def f(): pass; def g(): pass", "def main():", "    f()"] 1
  "'def' statement must be on its own line"
#guard syntaxErr (inMain ["var y = 0; match = 1"]) 2 "'match' statement must be on its own line"
#guard syntaxErr (inMain ["if True: match = 1"]) 2 "'match' statement must be on its own line"
-- In a struct: a `;` where a member starts, `;;`, a method after a `;`, a
-- string literal or an expression joined to a field, and `;` after the
-- struct's `:` or a decorator.
#guard syntaxAt ["struct S:", "    ; var x: Int", "def main():", "    print(1)"] 2
#guard syntaxAt ["struct S:", "    var x: Int;;", "def main():", "    print(1)"] 2
#guard syntaxErr ["struct S:", "    var x: Int; def f(self): pass", "def main():", "    print(1)"]
  2 "'def' statement must be on its own line"
#guard syntaxAt ["struct S:", "    \"\"\"d\"\"\"; var x: Int", "def main():", "    print(1)"] 2
#guard syntaxAt ["struct S:", "    var x: Int; \"\"\"d\"\"\"", "def main():", "    print(1)"] 2
#guard syntaxAt ["struct S:", "    var x: Int; print(1)", "def main():", "    print(1)"] 2
-- A string literal is a struct's docstring only alone on its line.
#guard syntaxErr ["struct S:", "    \"\"\"d\"\"\" var x: Int", "def main():", "    print(1)"] 2
  "bare expressions must not appear within structs"
#guard syntaxErr ["struct S:", "    var x: Int", "    \"d\" pass", "def main():", "    print(1)"] 3
  "bare expressions must not appear within structs"
#guard runLines ["struct S:", "    \"\"\"d\"\"\"", "    var x: Int", "    \"e\"",
  "    def __init__(out self): self.x = 1", "def main():", "    var s = S(); print(s.x)"] ==
  some (.finished ["1"])
#guard syntaxAt ["struct S:;", "    var x: Int", "def main():", "    print(1)"] 1
#guard syntaxAt ["@fieldwise_init;", "struct S:", "    var x: Int", "def main():", "    print(1)"]
  1

end MojoGrimoireTest.Parse.Semicolons
