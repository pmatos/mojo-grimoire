import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a type that names a declaration the program does not have (#237).
A type, or an element type at any depth, that names a struct the program
does not declare is `unknownVariable` of the name: in a variable's
annotation, a parameter's type, a result, a struct's field, and the element
type of `List[…]`, with or without arguments. It comes before the
declaration's initializer and a name declared twice, and after the
`valueAsType` of a name that a variable hides.
-/

namespace MojoGrimoireTest.Parse.UnknownTypes

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`; a syntax error gives
`none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parse ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- Whether the program whose lines are `ls` is rejected with `e` in `d`. -/
private def rejectsIn (d : Name) (ls : List String) (e : CheckError) : Bool :=
  runLines ls == some (.rejected ⟨d, e⟩)

private def inMain (body : List String) : List String := "def main():" :: body.map ("    " ++ ·)

-- A variable's annotation, a parameter's type and a result.
#guard rejectsIn "main" (inMain ["var x: Nope = 1", "print(1)"]) (.unknownVariable "Nope")
#guard rejectsIn "main" (inMain ["var x: Nope", "x = 1", "print(1)"]) (.unknownVariable "Nope")
#guard rejectsIn "f" ["def f(x: Nope):", "    pass", "def main():", "    print(1)"]
  (.unknownVariable "Nope")
#guard rejectsIn "f" ["def f() -> Nope:", "    pass", "def main():", "    print(1)"]
  (.unknownVariable "Nope")

-- A struct's field, and an element type at any depth.
#guard rejectsIn "S" ["@fieldwise_init", "struct S(Movable):", "    var x: Nope",
  "def main():", "    print(1)"] (.unknownVariable "Nope")
#guard rejectsIn "S" ["@fieldwise_init", "struct S(Movable):", "    var x: List[Nope]",
  "def main():", "    print(1)"] (.unknownVariable "Nope")
#guard rejectsIn "f" ["def f(x: List[Nope]):", "    pass", "def main():", "    print(1)"]
  (.unknownVariable "Nope")
#guard rejectsIn "f" ["def f(x: Array[List[Nope], 2]):", "    pass", "def main():",
  "    print(1)"] (.unknownVariable "Nope")

-- The element type of `List[…]`, with no argument, with one, and with no
-- declared type.
#guard rejectsIn "main" (inMain ["var xs: List[Nope] = List[Nope]()", "print(len(xs))"])
  (.unknownVariable "Nope")
#guard rejectsIn "main" (inMain ["var xs = List[Nope]([1])", "print(len(xs))"])
  (.unknownVariable "Nope")

-- It comes before the initializer and a name declared twice.
#guard rejectsIn "main" (inMain ["var x: Nope = zz", "print(1)"]) (.unknownVariable "Nope")
#guard rejectsIn "main" (inMain ["var x = 1", "var x: Nope = 1", "print(1)"])
  (.unknownVariable "Nope")

-- A name that a variable hides is `valueAsType` first.
#guard rejectsIn "main" (inMain ["var Nope = 1", "var x: List[Nope] = List[Nope]()", "print(Nope)"])
  (.valueAsType "Nope")

end MojoGrimoireTest.Parse.UnknownTypes
