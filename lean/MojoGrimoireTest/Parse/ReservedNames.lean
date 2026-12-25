import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the reserved words and of the names no declaration may bind
(#929, #921). The pinned compiler fails to parse a variable, a `ref`
binding, an assignment, a parameter, a field, a function, a struct, a
type, a conformance or an operand named by a reserved word such as
`class`, `in` or `match`, with "unexpected token in expression",
"expected argument name", "expected name for 'var' declaration",
"'W' cannot be used as a function name in this context" or "expected
struct name", or a message of the construct the word starts, such as
"expected '(' after 'comptime'", at the line of the word, or of the token
after it for a word that starts an expression, and at the body of a lambda in
result position (`conformance-parse-rejections.md`). It
fails to parse a declaration that binds `None` or
`__is_run_in_comptime_interpreter` in the same way. The model gives a
syntax error at that line, which the driver reports with exit 3. A
method and a field read after `.` may still have any of these names, and
`alias`, and names that only contain a reserved word, such as `classy`,
`_class` or `Class`, are names everywhere.
-/

namespace MojoGrimoireTest.Parse.ReservedNames

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- Why the driver does not read the program whose lines are `ls`. -/
private def readError (ls : List String) : Option ReadError :=
  match readLines ls with
  | .error e => some e
  | .ok _ => none

/-- Whether the program whose lines are `ls` is a syntax error at the
line `n`. -/
private def syntaxAt (ls : List String) (n : Nat) : Bool :=
  (readError ls).any fun
    | .syntax e => e.line == n
    | _ => false

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match readLines ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- Each position where a declaration binds the name `w`, as a program
that prints `1` or `2` when `w` is a name, with the line of `w`. -/
private def bindings (w : String) : List (List String × Nat) :=
  [(["def main():", s!"    var {w} = 1", s!"    print({w})"], 2),
   (["def main():", s!"    var {w}: Int = 1", s!"    print({w})"], 2),
   (["def main():", "    var x = 1", s!"    ref {w} = x", s!"    print({w})"], 3),
   ([s!"def f({w}: Int) -> Int:", s!"    return {w}", "def main():", "    print(f(1))"], 1),
   ([s!"def f(var {w}: Int) -> Int:", s!"    return {w}", "def main():", "    print(f(1))"], 1),
   ([s!"def f(mut {w}: Int):", s!"    {w} = 2", "def main():", "    var x = 1", "    f(x)",
     "    print(x)"], 1),
   (["@fieldwise_init", "struct S(Movable):", s!"    var {w}: Int", "def main():",
     "    var s = S(1)", "    print(1)"], 3),
   ([s!"def {w}() -> Int:", "    return 1", "def main():", "    print(1)"], 1),
   ([s!"struct {w}(Movable):", "    var x: Int", "    def __init__(out self):", "        self.x = 1",
     "def main():", "    print(1)"], 1)]

/-- Each other position where the name `w` stands, as a program that the
model rejects when `w` is an ordinary name of no declaration, with the line
of the error. A result starting with `lambda:` fails at its body. -/
private def uses (w : String) : List (List String × Nat) :=
  [(["def main():", s!"    {w} = 1", s!"    print({w})"], 2),
   (["def main():", "    var x = 1", s!"    print(x + {w})"], 3),
   (["def main():", s!"    var x: {w} = 1", "    print(x)"], 2),
   ([s!"def f() -> {w}:", "    return 1", "def main():", "    print(1)"],
     if w == "lambda" then 2 else 1),
   ([s!"struct S({w}):", "    var x: Int", "    def __init__(out self):", "        self.x = 1",
     "def main():", "    print(1)"], 1)]

-- Every reserved word in every position gives a syntax error at the expected line.
#guard reservedWords.all fun w => (bindings w ++ uses w).all fun (ls, n) => syntaxAt ls n
-- The first token after the colon can be on the same line, after
-- comments, or absent. A reference result follows the same rule (#1012).
#guard syntaxAt ["def f() -> lambda: return 1"] 1
#guard syntaxAt ["def f() -> lambda :", "", "    # body", "    pass"] 4
#guard syntaxAt ["struct S:", "    var x: Int", "    def f(self) -> lambda:", "        return self.x"] 4
#guard syntaxAt ["def f(a: Int) -> ref [a] lambda:", "    return a"] 2
#guard syntaxAt ["def f() -> lambda:"] 1
#guard syntaxAt ["def f() -> lambda:", ""] 2
#guard syntaxAt ["struct S:", "    var x: Int", "    def f(self) -> lambda:", ""] 4
#guard syntaxAt ["def f() -> lambda", "    return 1"] 1
#guard syntaxAt ["def main():", "    var lambda: Int"] 2
#guard syntaxAt ["def main():", "    var x = 1", "    ref lambda: Int = x"] 3

-- So is every keyword, which `reservedWords` extends.
#guard ["def", "struct", "while", "pass", "and", "not", "True", "break"].all fun w =>
  (bindings w).all fun (ls, n) => syntaxAt ls n
-- `mut`, `out`, `deinit` and `raises` are not keywords (#78): each names a
-- local, a `ref` binding, a function, a struct, a type and a field.
private def contextualNames : List String := ["mut", "out", "deinit", "raises"]
private def prints (ls : List String) (out : List String) : Bool :=
  runLines ls == some (.finished out)
#guard contextualNames.all fun w => prints ["def main():", s!"    var {w} = 3", s!"    print({w})"] ["3"]
#guard contextualNames.all fun w =>
  prints ["def main():", "    var x = 3", s!"    ref {w} = x", s!"    {w} += 1", "    print(x)"] ["4"]
#guard contextualNames.all fun w =>
  prints [s!"def {w}() -> Int:", "    return 3", "def main():", s!"    print({w}())"] ["3"]
#guard contextualNames.all fun w =>
  prints ["@fieldwise_init", s!"struct {w}(Movable):", "    var x: Int",
    s!"def f(s: {w}) -> Int:", "    return s.x", "def main():", s!"    var s: {w} = {w}(3)",
    "    print(f(s))"] ["3"]
#guard contextualNames.all fun w =>
  prints ["@fieldwise_init", "struct S(Movable):", s!"    var {w}: Int", "def main():",
    "    var s = S(3)", s!"    s.{w} += 1", s!"    print(s.{w})"] ["4"]

-- A reserved word ends the line: the error is at the line of the word.
#guard syntaxAt ["def f() -> Int:", "    return class", "def main():", "    print(1)"] 2
#guard syntaxAt ["def main():", "    var x = (1 +", "        yield)", "    print(x)"] 3
-- An operand, a type or a conformance that starts with `not`, `var`,
-- `ref`, `async`, `await` or `comptime` is an expression or a pattern of
-- the keyword's own, whose error is at the next token: here the closing
-- bracket on the line after the word, as the compiler reports
-- "unexpected token in expression", "expected '(' for argument list" or
-- "expected '(' after 'comptime'". Other keywords, such as `lambda`,
-- `class`, `def` and `struct`, stay at their own line, as does a
-- declared name.
private def operandLines (w : String) : List (List String × Nat) :=
  [(["def main():", "    var x = 1", "    print(x +", s!"        {w}", "    )"], 4),
   (["def main():", "    var x: List[", s!"        {w}", "    ] = []", "    print(1)"], 3),
   (["struct S(", s!"    {w}", "    ):", "    var x: Int", "def main():", "    print(1)"], 2)]
#guard expressionKeywords.all fun w => (operandLines w).all fun (ls, n) => syntaxAt ls (n + 1)
#guard ["lambda", "class", "def", "struct"].all fun w =>
  (operandLines w).all fun (ls, n) => syntaxAt ls n
-- `var` alone on its line stands before the expression of the next one: the
-- program is read, and the checker finds no place in it.
#guard readError ["def main():", "    var", "    print(1)"] == none

-- `None` and `__is_run_in_comptime_interpreter` bind no declaration.
#guard unbindableNames.all fun w => (bindings w).all fun (ls, n) => syntaxAt ls n
#guard readError ["def main():", "    var None = 1", "    print(None)"] ==
  some (.syntax ⟨2, "`None` cannot be the name of a declaration"⟩)
#guard readError ["def None() -> Int:", "    return 1", "def main():", "    print(1)"] ==
  some (.syntax ⟨1, "`None` cannot be the name of a declaration"⟩)
#guard readError ["def main():", "    var class = 1", "    print(class)"] ==
  some (.syntax ⟨2, "`class` is a keyword"⟩)
-- An assignment to either is still `immutablePlace`, as the compiler's
-- "expression must be mutable in assignment" (#890). `NoneValues` tests
-- `None` as a value and a type.
#guard unbindableNames.all fun w =>
  runLines ["def main():", s!"    {w} = 1"] == some (.rejected ⟨"main", .immutablePlace (.var w)⟩)

/-- A struct with a method named `w`, which another method calls, then
`main`, which calls both. -/
private def method (w : String) : List String :=
  ["struct S(Movable):", "    var n: Int", "    def __init__(out self):", "        self.n = 1",
   s!"    def {w}(self) -> Int:", "        return self.n", "    def other(self) -> Int:",
   s!"        return self.{w}() + 1", "def main():", "    var s = S()", s!"    print(s.{w}())",
   "    print(s.other())"]

-- A method may have either name, and a name after `.` may be either, as
-- in the compiler, which prints `1` and `2`, and reports `s.W` as "'S'
-- value has no attribute 'W'". `Subset` tests the keywords, reserved words
-- included, in the same two positions.
#guard unbindableNames.all fun w =>
  runLines (method w) == some (.finished ["1", "2"])
#guard unbindableNames.all fun w =>
  runLines ["@fieldwise_init", "struct S(Movable):", "    var n: Int", "def main():",
    "    var s = S(1)", s!"    print(s.{w})"] == some (.rejected ⟨"main", .unknownAttribute "S" (quotedName w)⟩)

-- `alias`, and names that hold a reserved word or `None`, are names in
-- every position where a declaration binds one, as in the compiler.
#guard ["alias", "classy", "_class", "Class", "matchy", "Match", "None_", "_None"].all fun w =>
  (bindings w).all fun (ls, _) => (runLines ls).any fun
    | .finished out => out == ["1"] || out == ["2"]
    | _ => false

end MojoGrimoireTest.Parse.ReservedNames
