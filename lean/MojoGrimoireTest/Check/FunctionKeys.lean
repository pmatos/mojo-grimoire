import MojoGrimoire.Check.Generics

/-!
Tests of function types as type arguments (`MojoGrimoire.Check.functionKey`): the
name of each type gives the type back.
-/

namespace MojoGrimoireTest.Check.FunctionKeys

open MojoGrimoire.Core MojoGrimoire.Check

private def program : Program :=
  { structs := [⟨"S", [("x", .int)], .none, true, none, none, [], [], false, [], false, [], false, [], []⟩], funs := [] }

private def back (t : Ty) : Bool := (typeArgTy program (tyKey t)).toOption == some t

private def fn (ps : List (Option Name × Conv × Ty)) (r : Ty) (effect : Effect := .plain) : Ty := .fn (.ofList ps) r effect

private def plain : Ty := fn [(none, .read, .int)] .int

/-- info: "def(Int) thin -> Int" -/
#guard_msgs in #eval tyKey plain

/-- info: "def(mut a: Int, List[S], /, var b: Bool = True, *, c: def(Int) thin -> Int) thin raises -> None" -/
#guard_msgs in #eval tyKey <|
  fn [(some "/ a", .mutable, .int), (none, .read, .list (.struct "S")), (some "b = True", .owned, .bool), (some "* c", .read, plain)]
    .noneType .mayRaise

#guard back plain
#guard back (fn [] .noneType)
#guard back (fn [(none, .read, plain), (some "g", .read, plain)] plain .mayRaise)
#guard back (fn [(some "/ a", .mutable, .int), (some "b = True", .owned, .bool), (some "* c", .read, .list (.struct "S"))] .bool)
#guard back .noneType

-- `def(*a: Int) thin`, and `def(Int) thin abi("C") -> Int`: no instance takes them.
#guard tyKey (fn [(some "** a", .read, .int)] .noneType) == "?"
#guard tyKey (fn [(none, .read, .int)] .int .abiC) == "?"

-- `raises` may stand before `thin`, and a type without `thin` is a trait.
#guard (typeArgTy program "def(Int) raises thin -> Int").toOption == some (fn [(none, .read, .int)] .int .mayRaise)
#guard (typeArgTy program "def(Int) -> Int").toOption == none

end MojoGrimoireTest.Check.FunctionKeys
