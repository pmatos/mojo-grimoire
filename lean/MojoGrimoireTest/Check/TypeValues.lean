import MojoGrimoire.Driver.Main
import MojoGrimoire.Interp.Run

/-!
Tests of the names of types, functions and modules used as values (#1597):
what each use of such a name is, by the rule of `tests/sweep/names-values/`,
where the compiler's results are recorded.
-/

namespace MojoGrimoireTest.Check.TypeValues

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program does whose `main` has the lines `body`, after a struct
`S`, a function `f` and two functions `g`: the class of its error, the lines it
prints, or `outside` when the model does not read it. -/
private def does (body : List String) : String :=
  let lines := ["struct S:", "    var x: Int",
    "    def __init__(out self, x: Int):", "        self.x = x",
    "    def m(self) -> Int:", "        return self.x",
    "def f(x: Int) -> Int:", "    return x + 1", "def g(x: Int) -> Int:", "    return x",
    "def g(x: Bool) -> Int:", "    return 0", "def main():"] ++ body.map ("    " ++ ·)
  match parseSubset ("\n".intercalate lines) with
  | .error _ => "outside"
  | .ok p => match run p 10000 with
    | .finished out => "prints " ++ " ".intercalate out
    | .rejected r => CheckError.className r.error
    | _ => "stops"

-- A type's name is a value that nothing can be done with.
#guard ["Int", "String", "S"].all fun n => does ["_ = " ++ n] == "prints "
#guard ["Int", "String", "S"].all fun n => does [s!"print({n})"] == "notPrintable"
#guard ["Int", "String", "S"].all fun n => does ["var a = " ++ n] == "typeAsValue"
#guard ["Int", "String", "S"].all fun n => does ["var a: Int = " ++ n] == "typeMismatch"
#guard ["Int", "S"].all fun n => does [s!"print(f({n}))"] == "typeMismatch"
#guard does ["print(S + 1)"] == "missingMethod"
#guard does ["print(Int + 1)"] == "typeMismatch"
#guard does ["if S:", "    pass"] == "missingMethod"
#guard does ["if Int:", "    pass"] == "typeMismatch"
#guard ["Int", "S"].all fun n => does [s!"for i in {n}:", "    pass"] == "missingMethod"
#guard ["Int", "S"].all fun n => does [s!"{n} = 1"] == "immutablePlace"
-- Two of them can be compared, and a lacked member is an unknown attribute.
#guard does ["print(Int == Int, Int == Bool, Int != Bool)"] == "prints True False True"
#guard does ["print(S.y)"] == "unknownAttribute"
-- A function's name is a value of the function's type.
#guard does ["var h = f", "print(h(1))"] == "prints 2"
#guard does ["print(f)"] == "notPrintable"
#guard does ["var a: Int = f"] == "typeMismatch"
-- Of several functions of a name, the type that is expected chooses one.
#guard does ["var h: def(Bool) thin -> Int = g", "print(h(True))"] == "prints 0"
#guard does ["var h = g"] == "ambiguousCall"
#guard does ["var h: Int = g"] == "typeMismatch"
-- A variable hides each of them.
#guard does ["var S = 1", "print(S)"] == "prints 1"
#guard does ["var f = 2", "print(f)"] == "prints 2"

end MojoGrimoireTest.Check.TypeValues
