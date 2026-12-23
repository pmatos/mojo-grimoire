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
#guard first ["def main():", "    f(1)", "    print(nosuch)", "def f(a):", "    pass"] == some (.inr 4)
#guard first ["def main():", "    f()", "    print(nosuch)", "def f():", "    print(1 +)"] == unknown

-- The conditions of a chain are read before its blocks.
#guard first ["def main():", "    if True:", "        print(nosuch)", "    elif 1 +:", "        pass"] == some (.inr 4)
#guard first ["def main():", "    if True:", "        print(nosuch)", "    else:", "        print(1 +)"] == unknown

-- What follows a complete field is an error of the round of the methods.
#guard first ["struct S:", "    var a: Int 3", "def main():", "    print(nosuch)"] == unknown

-- What needs the whole function comes after every syntax error.
#guard first ["def main():", "    var x: Int", "    print(x)", "    print(1 +)"] == some (.inr 4)

end MojoGrimoireTest.Parse.FirstError
