import MojoGrimoire.Driver.Main
import MojoGrimoire.Parse.FirstError

/-!
Tests of which error of a program with a syntax error comes first (#1600). Each
expected outcome is the compiler's (the pinned nightly), recorded for programs of the
same form in `tests/sweep/syntax/order_*.cases.json` and `tests/parse/syntax_*.cases.json`.
-/

namespace MojoGrimoireTest.Parse.FirstError

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check

/-- The first error of the program of the lines `lines`: the class of a rejection, or
the line of a syntax error. -/
private def first (lines : List String) : Option (String ⊕ Nat) :=
  match readProgram ("\n".intercalate lines ++ "\n") with
  | .error (.syntax e) => some (.inr e.line)
  | .error (.rejected r) => some (.inl (MojoGrimoire.Driver.CheckError.className r.error))
  | _ => none

private def unknown : Option (String ⊕ Nat) := some (.inl "unknownVariable")

-- Within a function, the earlier statement has the first error.
#guard first ["def main():", "    print(nosuch)", "    print(1 +)"] == unknown
#guard first ["def main():", "    print(1 +)", "    print(nosuch)"] == some (.inr 2)
#guard first ["def main():", "    if True:", "        print(nosuch)", "    print(1 +)"] == unknown

-- An error at file scope comes before all others.
#guard first ["def main():", "    print(nosuch)", "print(1)"] == some (.inr 3)

-- The functions come before the methods, wherever these stand.
#guard first ["struct S:", "    def m(self):", "        print(1 +)", "def main():", "    print(nosuch)"] == unknown
#guard first ["struct S:", "    def m(self):", "        print(nosuch)", "def main():", "    print(1 +)"] == some (.inr 5)

-- A signature is read at its first use, and a body in its place.
#guard first ["def main():", "    f(1)", "    print(nosuch)", "def f(a: Int b):", "    pass"] == some (.inr 4)
#guard first ["def main():", "    f()", "    print(nosuch)", "def f():", "    print(1 +)"] == unknown

-- The conditions of a chain are read before its blocks.
#guard first ["def main():", "    if True:", "        print(nosuch)", "    elif 1 +:", "        pass"] == some (.inr 4)
#guard first ["def main():", "    if True:", "        print(nosuch)", "    else:", "        print(1 +)"] == unknown

-- What follows a complete field is an error of the round of the methods.
#guard first ["struct S:", "    var a: Int 3", "def main():", "    print(nosuch)"] == unknown

-- A signature with a syntax error stays a declaration, so that its uses are none.
#guard first ["def main():", "    print(nosuch)", "    f(1)", "def f(a: Int b):", "    pass"] == unknown
#guard first ["def f(s: S):", "    pass", "def main():", "    print(nosuch)", "struct S(:", "    pass"] == some (.inr 5)
#guard first ["def main():", "    print(g(1))", "fn g(n: Int) -> Int:", "    return n"] == some (.inr 3)

-- A line whose indentation matches no block is an error in its turn.
#guard first ["struct S:", "    var a: Nosuch", "  def k(self):", "        pass", "def main():", "    pass"] == some (.inr 3)
#guard first ["def f(a: Nosuch):", "    pass", "  def g():", "    pass", "def main():", "    pass"] == unknown
#guard first ["def main():", "    print(nosuch)", "comptime A = 1", "  def g():", "    pass"] == unknown

-- A decorator stands alone on its line, at the column of what it decorates.
#guard first ["def main():", "    print(nosuch)", "@fieldwise_init struct S:", "    var x: Int"] == some (.inr 3)
#guard first ["struct S:", "@fieldwise_init", "    var n: Int", "def main():", "    print(nosuch)"] == some (.inr 3)
#guard first ["  @fieldwise_init", "struct S:", "    var a: Int", "def main():", "    print(nosuch)"] == some (.inr 1)

-- A trait holds no field.
#guard first ["trait T:", "    var x: Nope", "def main():", "    print(1 +)"] == some (.inl "invalidType")
#guard first ["def main():", "    print(1 +)", "trait T:", "    var x: Int"] == some (.inr 2)

-- What follows a complete statement on its line is an error after it.
#guard first ["def main():", "    print(nosuch) y"] == unknown
#guard first ["def main():", "    var k = 0", "    k nosuch"] == some (.inr 3)
#guard first ["def main():", "    if nosuch y:", "        pass"] == some (.inr 2)
#guard first ["def main():", "    print print(1)"] == some (.inr 2)

-- The initializers' signatures come before a field, and after what is no member.
#guard first ["struct M:", "    var x Int", "    def __init__(out self, y: Nope):", "        pass", "def main():", "    pass"] == unknown
#guard first ["struct M:", "    print(1)", "    def __init__(out self, y: Nope):", "        pass", "def main():", "    pass"] == some (.inr 2)

-- What needs the whole function comes after every syntax error.
#guard first ["def main():", "    var x: Int", "    print(x)", "    print(1 +)"] == some (.inr 4)

end MojoGrimoireTest.Parse.FirstError
