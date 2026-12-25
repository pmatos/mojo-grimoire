import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of `Self` in field types (#203), of a struct's body on the line
of its `:` (#925), of a struct's and a field's docstrings (#939), and of
`"""` strings that span lines. The
pinned compiler reads fields and `pass` that `;` joins on the line of the
`:`, where a method is "'def' statement must be on its own line". It takes
a string literal alone on the first line of a struct's body as the
struct's docstring, and one alone on the line after a field that no `;`
ends as the field's; any other string literal in a struct's body is "bare
expressions must not appear within structs", and a body that holds only
the struct's docstring is "body must not be empty". The model gives a
syntax error at that line, which the driver reports with exit 3; the
first errors are listed in `docs/decisions/conformance-parse-docstrings.md`.
-/

namespace MojoGrimoireTest.Parse.StructBodies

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

/-- A `main` that prints `1`, after the struct whose lines are `ls`. -/
private def withMain (ls : List String) : List String := ls ++ ["def main():", "    print(1)"]

/-- The compiler's first error for a bare expression in a struct. -/
private def bare : String := "bare expressions must not appear within structs"

/-- The compiler's first error for an empty body. -/
private def empty : String :=
  "body must not be empty; use 'pass' or check that the lines below are indented"

-- A body on the line of the `:`, with and without a `;` at its end, and
-- a `;` that starts the next line.
#guard runLines (withMain ["struct S: pass"]) == some (.finished ["1"])
#guard runLines (withMain ["struct S: pass;"]) == some (.finished ["1"])
#guard runLines ["@fieldwise_init", "struct S(Copyable): var x: Int; var y: Int;",
  "def main():", "    var s = S(1, 2)", "    print(s.x + s.y)"] == some (.finished ["3"])
#guard runLines ["@fieldwise_init", "struct S(Copyable): var x: Int", "def main():",
  "    var s = S(4)", "    print(s.x)"] == some (.finished ["4"])
#guard runLines ["@fieldwise_init", "struct S(Copyable): pass", "    ; var x: Int",
  "def main():", "    var s = S(5)", "    print(s.x)"] == some (.finished ["5"])
-- A method, a docstring or an expression there.
#guard syntaxErr (withMain ["struct S: def f(self): pass"]) 1
  "'def' statement must be on its own line"
#guard syntaxErr (withMain ["struct S: var x: Int; def f(self): pass"]) 1
  "'def' statement must be on its own line"
#guard syntaxErr (withMain ["struct S: \"\"\"Doc.\"\"\""]) 1 empty
#guard syntaxErr (withMain ["struct S: \"\"\"Doc.\"\"\"; var x: Int"]) 1 bare
#guard syntaxErr (withMain ["struct S: var x: Int", "    var y: Int"]) 2
  "expected a struct or a function"

-- The struct's docstring and the fields' docstrings.
#guard runLines (withMain ["struct S:", "    \"\"\"Doc.\"\"\"", "    pass"]) ==
  some (.finished ["1"])
#guard runLines (withMain ["struct S:", "    var x: Int", "    \"\"\"A.\"\"\"", "    var y: Int",
  "    \"\"\"B.\"\"\"  # c"]) == some (.finished ["1"])
#guard runLines (withMain ["struct S:", "    var x: Int; var y: Int", "    \"\"\"Doc.\"\"\""]) ==
  some (.finished ["1"])
#guard runLines (withMain ["struct S:", "    var x: Int", "", "    # c", "    \"\"\"A.\"\"\""]) ==
  some (.finished ["1"])
#guard runLines (withMain ["struct S:", "    var x: Int", "    \"\"\"A.\"\"\"", "    ;",
  "    var y: Int"]) == some (.finished ["1"])
#guard runLines ["@fieldwise_init", "struct S(Copyable):", "    var x: Int", "    \"\"\"A.\"\"\"",
  "    ; var y: Int", "    \"\"\"B.\"\"\"", "def main():", "    var s = S(1, 2)",
  "    print(s.y)"] == some (.finished ["2"])
-- A second docstring, one after `pass`, a method or a `;`, and a body that
-- holds only the struct's docstring.
#guard syntaxErr (withMain ["struct S:", "    \"\"\"Doc.\"\"\"", "    \"b\"", "    var x: Int"]) 3
  bare
#guard syntaxErr (withMain ["struct S:", "    var x: Int", "    \"\"\"A.\"\"\"", "    \"\"\"B.\"\"\""])
  4 bare
#guard syntaxErr (withMain ["struct S:", "    pass", "    \"\"\"Doc.\"\"\""]) 3 bare
#guard syntaxErr (withMain ["struct S:", "    def f(self): pass", "    \"\"\"Doc.\"\"\""]) 3 bare
#guard syntaxErr (withMain ["struct S:", "    \"\"\"Doc.\"\"\"", "    def f(self): pass",
  "    \"\"\"D.\"\"\""]) 4 bare
#guard syntaxErr (withMain ["struct S:", "    var x: Int;", "    \"\"\"A.\"\"\""]) 3 bare
#guard syntaxErr (withMain ["struct S:", "    var x: Int; pass", "    \"\"\"A.\"\"\""]) 3 bare
#guard syntaxErr (withMain ["struct S:", "    var x: Int", "    \"\"\"A.\"\"\"; var y: Int"]) 3
  bare
#guard syntaxErr (withMain ["struct S:", "    \"\"\"Doc.\"\"\""]) 2 empty
#guard syntaxErr (withMain ["struct S:", "    \"\"\"Doc.", "    more.\"\"\""]) 3 empty

-- `"""` strings that span lines: a struct's docstring, a function's, a
-- string printed, and the lines of the statements after them.
#guard runLines (withMain ["struct S:", "    \"\"\"Doc.", "", "    # not a comment",
  "    \"\"\"", "    var x: Int"]) == some (.finished ["1"])
#guard runLines ["def f():", "    \"\"\"Doc.", "    more.\"\"\"", "    print(1)", "def main():",
  "    f()"] == some (.finished ["1"])
#guard runLines ["def main():", "    print(\"\"\"a", "  b\"\"\", 1)", "    print(2)"] ==
  some (.finished ["a", "  b 1", "2"])
#guard outside ["def main():", "    \"\"\"Doc.", "    more.\"\"\"", "    print(1)",
  "    var s = String(1).resize(2)"] 5 (outsideStringMember "resize")
#guard syntaxErr ["def main():", "    print(1)", "    print(\"\"\"a", "    print(2)"] 3
  "unterminated string"
#guard syntaxErr ["def main():", "    print(\"\"\"a", "b\"\"\", \"\"\"c", "    print(2)"] 3
  "unterminated string"

-- Each field's Self is its own struct, including under list and array
-- constructors. No enclosing struct supplies Self to a free function.
#guard
  match readLines (withMain ["struct A(Movable):", "    var x: Self",
    "struct B(Movable):", "    var xs: List[Array[Self, 2]]"]) with
  | .ok prog => prog.structs.map (·.fields) ==
      [[("x", .struct "A")], [("xs", .list (.array (.struct "B") 2))]]
  | .error _ => false
#guard runLines (withMain ["struct T(Movable):", "    var y: Self"]) ==
  some (.rejected ⟨"T", .recursiveStruct "T"⟩)
#guard runLines (withMain ["struct T(Movable):", "    var y: Array[Self, 2]"]) ==
  some (.rejected ⟨"T", .recursiveStruct "T"⟩)
#guard runLines (withMain ["struct T(Movable):", "    var x: Int",
  "def f(x: List[Self]):", "    pass"]) ==
  some (.rejected ⟨"f", .unknownVariable "Self"⟩)

-- The unresolved name is Self, before an initializer or an argument.
#guard runLines ["def main():", "    var x = Self()"] ==
  some (.rejected ⟨"main", .unknownVariable "Self"⟩)
#guard runLines ["def main():", "    Self(zz)"] ==
  some (.rejected ⟨"main", .unknownVariable "Self"⟩)
#guard runLines ["def main():", "    var x: Self = zz"] ==
  some (.rejected ⟨"main", .unknownVariable "Self"⟩)
#guard runLines ["def main():", "    var xs = List[Self](missing)"] ==
  some (.rejected ⟨"main", .unknownVariable "Self"⟩)
#guard runLines ["def main():", "    f(zz)", "def f(x: Self):", "    pass"] ==
  some (.rejected ⟨"f", .unknownVariable "Self"⟩)

-- Like List[Node], List[Self] has a fixed size. With or
-- without a destructor the initializer builds the same empty list.
#guard runLines ["struct Node(Movable):", "    var children: List[Self]",
  "    def __init__(out self):", "        self.children = List[Self]()",
  "def main():", "    var n = Node()", "    print(len(n.children))"] ==
  some (.finished ["0"])

end MojoGrimoireTest.Parse.StructBodies
