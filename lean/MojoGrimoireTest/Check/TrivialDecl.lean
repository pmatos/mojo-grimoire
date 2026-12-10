import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the rules that `TrivialRegisterPassable` sets on a declaration
(#217): every field's type is register-passable, and the struct declares
no destructor; a struct that breaks either is `traitConformance`. Each
verdict, and each order against the other errors of a declaration, is the
pinned compiler's (nightly 1.3.0.dev2026111905);
`tests/conformance/rejected/trivial_*` and `tests/conformance/order/type_217_*`
hold such programs.
-/

namespace MojoGrimoireTest.Check.TrivialDecl

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`, with a `main` that
prints `1` after them; a syntax error gives `none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parse ("\n".intercalate (ls ++ ["def main():", "    print(1)"])) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The struct `R`, `@fieldwise_init` and `TrivialRegisterPassable`, with
the members `ms`. -/
private def r (ms : List String) : List String :=
  ["@fieldwise_init", "struct R(TrivialRegisterPassable):"] ++ ms.map ("    " ++ ·)

private def trait (s : Name) : Option Outcome :=
  some (.rejected ⟨s, .traitConformance s "TrivialRegisterPassable"⟩)

private def plain (name conf : String) : List String :=
  ["@fieldwise_init", s!"struct {name}({conf}):", "    var x: Int"]

-- Register-passable fields: `Int`, `Bool` and a struct that
-- declares the trait, declared before or after.
#guard runLines (r ["var x: Int", "var b: Bool"]) == some (.finished ["1"])
#guard runLines (plain "M" "TrivialRegisterPassable" ++ r ["var m: M"]) == some (.finished ["1"])
#guard runLines (r ["var m: M"] ++ plain "M" "TrivialRegisterPassable") == some (.finished ["1"])

-- Fields that are not: a list, an array, even of such structs, and a
-- struct that only moves or copies.
#guard runLines (r ["var xs: List[Int]"]) == trait "R"
#guard runLines (r ["var a: Array[Int, 2]"]) == trait "R"
#guard runLines (plain "M" "TrivialRegisterPassable" ++ r ["var a: Array[M, 2]"]) == trait "R"
#guard ["Movable", "Copyable", "ImplicitlyCopyable"].all fun c =>
  runLines (plain "M" c ++ r ["var m: M"]) == trait "R"

-- A destructor, under either name, before its own shape.
#guard runLines (r ["var x: Int", "def __deinit__(deinit self):", "    pass"]) == trait "R"
#guard runLines (r ["var x: Int", "def __del__(deinit self):", "    pass"]) == trait "R"
#guard runLines (r ["var x: Int", "def __deinit__(self):", "    pass"]) == trait "R"

-- The destructor comes before a field that is not register-passable, an
-- unknown field type and a repeated fieldwise initializer, and after two
-- fields of one name and a method named as a field.
#guard runLines (r ["var xs: List[Int]", "def __deinit__(deinit self):", "    pass"]) == trait "R"
#guard runLines (r ["var y: Nope", "def __deinit__(deinit self):", "    pass"]) == trait "R"
#guard runLines (r ["var x: Int", "def __init__(out self, x: Int):", "    self.x = x",
  "def __deinit__(deinit self):", "    pass"]) == trait "R"
#guard runLines (["struct R(TrivialRegisterPassable):", "    var x: Int", "    var x: Int",
  "    def __deinit__(deinit self):", "        pass"]) == some (.rejected ⟨"R", .duplicate "x"⟩)
#guard runLines (r ["var x: Int", "def x(self):", "    pass", "def __deinit__(deinit self):",
  "    pass"]) == some (.rejected ⟨"R", .duplicate "x"⟩)

-- A misfit field comes after an unknown field type, after the structs
-- its fields resolve, and before a repeated fieldwise initializer, a
-- field named `copy` and two methods of one name.
#guard runLines (r ["var xs: List[Int]", "var y: Nope"]) ==
  some (.rejected ⟨"R", .unknownVariable "Nope"⟩)
#guard runLines (r ["var x: Int", "var ms: List[M]"] ++
  ["struct M:", "    var x: Int", "    def __init__(out self, y: Nope):", "        pass"]) ==
  some (.rejected ⟨"M", .unknownVariable "Nope"⟩)
#guard runLines (r ["var x: Int", "var ys: List[Int]", "def __init__(out self, x: Int, var ys: List[Int]):",
  "    self.x = x", "    self.ys = ys^"]) == trait "R"
#guard runLines (r ["var xs: List[Int]", "var copy: Int"]) == trait "R"
#guard runLines (r ["var xs: List[Int]", "def f(self):", "    pass", "def f(self):", "    pass"]) ==
  trait "R"

-- Without a misfit field, a repeated fieldwise initializer is reported.
#guard runLines (r ["var x: Int", "def __init__(out self, x: Int):", "    self.x = x"]) ==
  some (.rejected ⟨"R", .duplicate "__init__"⟩)

-- A struct declared before is resolved first, and an origin that names a
-- `read` `Int` comes before both rules of a struct its signature names.
#guard runLines (["struct S:", "    var x: Int", "    def __init__(out self, y: Nope):", "        pass"] ++
  r ["var xs: List[Int]"]) == some (.rejected ⟨"S", .unknownVariable "Nope"⟩)
#guard runLines (["def f(r: R, x: Int) -> ref [x] Int:", "    return x"] ++ r ["var xs: List[Int]"]) ==
  some (.rejected ⟨"f", .escapingReference "f"⟩)
#guard runLines (["def f(r: R, x: Int) -> ref [x] Int:", "    return x"] ++
  r ["var x: Int", "def __deinit__(deinit self):", "    pass"]) ==
  some (.rejected ⟨"f", .escapingReference "f"⟩)

end MojoGrimoireTest.Check.TrivialDecl
