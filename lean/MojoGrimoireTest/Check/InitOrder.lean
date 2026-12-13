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
-- One of `Self` type, which the compiler accepts, is not accepted yet (#658).
#guard rejection (structA ["    def __init__(out self, deinit o: Self):\n        pass"]) ==
  some ("A", .invalidConvention "__init__")
-- The destructor comes before the initializers and the fields.
#guard rejection (structA [field, "    def __del__(deinit self):\n        pass",
  "    def __del__(deinit self):\n        pass"]) == some ("A", .duplicate "__deinit__")
-- The field types come in their order, after the initializers.
#guard rejection (structA [field, "    var g: NopeG"]) == some ("A", .unknownVariable "NopeF")

end MojoGrimoireTest.Check.InitOrder
