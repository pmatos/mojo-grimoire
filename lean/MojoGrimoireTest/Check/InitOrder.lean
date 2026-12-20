import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Infer

/-!
Tests of the order in which a struct's declaration is checked (#882): the
names of its members, its destructor, then its initializers in the order
they are declared, each with its shape, then its parameters one at a time,
the type before `deinit`, which only a parameter of `Self` type takes
(#1019), and before the name, then whether it repeats an
earlier one, and only then its field types. Each program was probed on the
pinned compiler; the recorded ones are under `tests/conformance/order/`.
-/

namespace MojoGrimoireTest.Check.InitOrder

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The rejection of the source `src`, or `none` when the parser or the
checker accepts it. -/
private def rejection (src : String) : Option (Name × CheckError) :=
  match parse src with
  | .error _ => none
  | .ok p => match checkProgram p with
    | .ok () => none
    | .error r => some (r.decl, r.error)

/-- `struct A` with the members `ms`, one per line, then `main`. -/
private def structA (ms : List String) : String :=
  "struct A:\n" ++ "\n".intercalate ms ++ "\n\ndef main():\n    print(1)\n"

private def field : String := "    var f: NopeF"
private def dupInit : String := "    def __init__(out self, p: Int, p: Int):\n        pass"
private def unkInit : String := "    def __init__(out self, t: NopeT):\n        pass"
private def boolInit (x : String) : String := s!"    def __init__(out self, {x}: Bool):\n        pass"

-- An initializer's repeated parameter comes before a field's unknown type,
-- wherever the field stands.
#guard rejection (structA [field, dupInit]) == some ("A", .duplicate "p")
#guard rejection (structA [dupInit, field]) == some ("A", .duplicate "p")
#guard rejection (structA ["    var f: Int", "    def __init__(out self, x: Int, x: Int):\n        self.f = 0"]) ==
  some ("A", .duplicate "x")
-- So does a repeated initializer.
#guard rejection (structA [field, boolInit "r", boolInit "r2"]) == some ("A", .duplicate "__init__")
-- The initializers are checked in their order, a repeat at the second.
#guard rejection (structA [unkInit, boolInit "r", boolInit "r2"]) == some ("A", .unknownVariable "NopeT")
#guard rejection (structA [boolInit "r", boolInit "r2", unkInit]) == some ("A", .duplicate "__init__")
#guard rejection (structA [boolInit "r", unkInit, boolInit "r2"]) == some ("A", .unknownVariable "NopeT")
#guard rejection (structA [boolInit "r", dupInit, boolInit "r2"]) == some ("A", .duplicate "p")
-- Each parameter in turn: its type, then its convention, then its name.
#guard rejection (structA ["    def __init__(out self, t: NopeT, t: NopeT):\n        pass"]) ==
  some ("A", .unknownVariable "NopeT")
#guard rejection (structA ["    def __init__(out self, u: Int, u: NopeT):\n        pass"]) ==
  some ("A", .unknownVariable "NopeT")
#guard rejection (structA ["    def __init__(out self, u: Int, u: Int, t: NopeT):\n        pass"]) ==
  some ("A", .duplicate "u")
#guard rejection (structA ["    def __init__(out self, deinit x: NopeT):\n        pass"]) ==
  some ("A", .unknownVariable "NopeT")
#guard rejection (structA ["    def __init__(out self, x: Int, x: Int, deinit y: Int):\n        pass"]) ==
  some ("A", .duplicate "x")
-- A `deinit` parameter of another type is `invalidSelf` (#1019).
#guard rejection (structA ["    def __init__(out self, deinit c: Int):\n        pass"]) ==
  some ("A", .invalidSelf "__init__")
#guard rejection (structA ["    def __init__(out self, deinit c: Int):\n        pass", dupInit]) ==
  some ("A", .invalidSelf "__init__")
#guard rejection (structA ["    def __init__(out self, deinit y: Int, x: Int, x: Int):\n        pass"]) ==
  some ("A", .invalidSelf "__init__")
-- One of `Self` type is accepted, as the compiler does (#658, #1594).
#guard (parse (structA ["    def __init__(out self, deinit o: Self):\n        pass"])).toOption.isSome
#guard rejection (structA ["    def __init__(out self, deinit o: Self):\n        pass"]) == none
-- The destructor comes before the initializers and the fields.
#guard rejection (structA [field, "    def __del__(deinit self):\n        pass",
  "    def __del__(deinit self):\n        pass"]) == some ("A", .duplicate "__deinit__")
-- The field types come in their order, after the initializers.
#guard rejection (structA [field, "    var g: NopeG"]) == some ("A", .unknownVariable "NopeF")

-- An initializer resolves each parameter's struct before the parameter
-- name, later parameters and a repeated initializer (#769). Resolving
-- `Pair`, on a cycle of arrays, finds no error: the cycle is rejected
-- after the bodies, so `h`'s body comes first.
private def withPair (params : String) (extra : List String := []) : String :=
  "\n".intercalate (["struct S(Movable):", "    var v: Int",
    s!"    def __init__(out self, {params}):", "        self.v = 1"] ++ extra ++
    ["def h():", "    var b: Bool = 6", "    print(b)",
     "struct Pair(Movable):", "    var halves: Array[Pair, 2]", "def main():", "    print(1)", ""])

private def body := some ("h", CheckError.typeMismatch .bool .int)

#guard rejection (withPair "x: List[Pair]") == body
#guard rejection (withPair "imm x: Array[Pair, 2]") == body
#guard rejection (withPair "x: Int, x: List[Pair]") == some ("S", .duplicate "x")
#guard rejection (withPair "x: List[Pair], y: Nope") == some ("S", .unknownVariable "Nope")
#guard rejection (withPair "y: Nope, x: List[Pair]") == some ("S", .unknownVariable "Nope")
#guard rejection (withPair "deinit x: List[Pair]") == some ("S", .invalidSelf "__init__")
#guard rejection (withPair "x: List[Pair]" ["    def __init__(out self, y: List[Pair]):",
  "        self.v = 1"]) == some ("S", .duplicate "__init__")
#guard ["mut", "var", "ref"].all fun c =>
  rejection (withPair s!"{c} x: Array[List[Pair], 2]") == body &&
    rejection (withPair s!"{c} x: List[Pair]") == body

-- Without fieldwise synthesis, a field leading back through an initializer
-- parameter is accepted, with or without a list field of the owner leading back.
private def backToS := (withPair "x: List[Pair]").replace "Array[Pair, 2]" "Array[S, 2]"

#guard rejection backToS == body
#guard rejection ((backToS.replace "var v: Int" "var v: List[Pair]").replace
  "self.v = 1" "self.v = List[Pair]()") == body

-- An array rejects the fieldwise struct. A direct field re-enters the
-- active initializer and rejects its owner instead (#1407).
private def fieldwiseBack := backToS.replace "struct Pair" "@fieldwise_init\nstruct Pair"

#guard rejection fieldwiseBack == some ("Pair", .recursiveStruct "Pair")
#guard rejection (fieldwiseBack.replace "Array[S, 2]" "S") == some ("S", .recursiveStruct "S")
#guard rejection (fieldwiseBack.replace "Array[S, 2]" "List[S]") == body

end MojoGrimoireTest.Check.InitOrder
