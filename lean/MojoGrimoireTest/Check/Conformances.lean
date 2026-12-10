import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Print.Source

/-!
Tests of the conformances a struct declares: the trait names it records,
the rejection of one that is not a trait of the prelude, `unknownVariable`
(#435), and where that error comes among a program's errors. Each program
is the one the pinned compiler's first error was probed with; the
recorded ones are `tests/conformance/rejected/struct_unknown_trait*` and
`tests/conformance/structs/trait_without_copying`.
-/

namespace MojoGrimoireTest.Check.Conformances

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Print

/-- The rejection of the source `src`, or `none` when the parser or the
checker accepts it. -/
private def rejection (src : String) : Option (Name × CheckError) :=
  match parse src with
  | .error _ => none
  | .ok p => match checkProgram p with
    | .ok () => none
    | .error r => some (r.decl, r.error)

/-- Whether the checker accepts the source `src`. -/
private def accepted (src : String) : Bool :=
  match parse src with
  | .error _ => false
  | .ok p => (checkProgram p).isOk

/-- `struct S` with the conformances `cs` and one `Int` field, and `main`
that prints `1`. -/
private def structOf (cs : List Name) : String :=
  "struct S(" ++ ", ".intercalate cs ++ "):\n    var x: Int\n\n\ndef main():\n    print(1)\n"

-- A conformance of no prelude trait is `unknownVariable` at the struct.
#guard rejection "struct S(Nope):\n    var x: Int\n\n\ndef main():\n    print(1)\n" ==
  some ("S", .unknownVariable "Nope")
#guard rejection "struct S(Movable, Nope):\n    var x: Int\n\n\ndef main():\n    print(1)\n" ==
  some ("S", .unknownVariable "Nope")
-- The first unknown trait in the source is the error.
#guard rejection (structOf ["Movable", "Nope", "Other"]) == some ("S", .unknownVariable "Nope")
#guard rejection (structOf ["Nope", "Other"]) == some ("S", .unknownVariable "Nope")
-- `_` names no trait: the compiler reads it as the discard pattern,
-- which is `unknownVariable` too (#770).
#guard rejection (structOf ["_"]) == some ("S", .unknownVariable "_")
#guard rejection (structOf ["Movable", "_"]) == some ("S", .unknownVariable "_")
#guard rejection (structOf ["_", "Nope"]) == some ("S", .unknownVariable "_")
-- An unknown trait comes before a requirement a known one lacks (#857),
-- wherever it stands.
#guard rejection (structOf ["Sized", "Nope"]) == some ("S", .unknownVariable "Nope")

-- Every prelude trait is a conformance the checker reads as a trait. The
-- compiler rejects some of these programs for a requirement the struct
-- does not implement, which the model does not check (#857).
#guard preludeTraits.all fun t => accepted (structOf [t])

-- The struct's conformances come before its fields, as the compiler
-- resolves them.
#guard rejection "struct S(Nope):\n    var x: Nope2\n\n\ndef main():\n    print(1)\n" ==
  some ("S", .unknownVariable "Nope")
-- Before a method that repeats a field's name, and before the
-- destructor's shape.
#guard rejection "struct S(Nope):\n    var m: Int\n\n    def m(self):\n        pass\n\n\ndef main():\n    print(1)\n" ==
  some ("S", .unknownVariable "Nope")
#guard rejection ("struct S(Nope):\n    var x: Int\n\n    def __del__(self, y: Int):\n        pass\n\n\n" ++
  "def main():\n    print(1)\n") == some ("S", .unknownVariable "Nope")
-- Before a `TrivialRegisterPassable` struct's destructor (#217).
#guard rejection ("struct S(TrivialRegisterPassable, Nope):\n    var x: Int\n\n" ++
  "    def __del__(deinit self):\n        pass\n\n\ndef main():\n    print(1)\n") ==
  some ("S", .unknownVariable "Nope")
-- Before the body of a function declared after the struct.
#guard rejection "struct S(Nope):\n    var x: Int\n\n\ndef main():\n    print(nope)\n" ==
  some ("S", .unknownVariable "Nope")
-- After the body of a function declared before the struct, and after a
-- duplicate struct of its name.
#guard rejection "def main():\n    print(nope)\n\n\nstruct S(Nope):\n    var x: Int\n" ==
  some ("main", .unknownVariable "nope")
#guard rejection "struct S(Nope):\n    var x: Int\n\n\nstruct S:\n    var y: Int\n\n\ndef main():\n    print(1)\n" ==
  some ("", .duplicate "S")
-- A struct that an earlier function's signature names resolves its
-- conformances before that function's origin error, as the compiler does.
#guard rejection ("def f(imm n: Int, s: S) -> ref [n] Int:\n    return n\n\n\n" ++
  "struct S(Nope):\n    var x: Int\n\n\ndef main():\n    print(1)\n") ==
  some ("S", .unknownVariable "Nope")
-- Before the flow phase's missing `main`.
#guard rejection "struct S(Nope):\n    var x: Int\n" == some ("S", .unknownVariable "Nope")
-- A struct resolved early through a field's list resolves its conformances
-- then, ahead of the declarations between them.
#guard rejection ("struct A:\n    var bs: Array[B, 1]\n\n\ndef f():\n    print(nope)\n\n\n" ++
  "struct B(Nope):\n    var x: Int\n\n\ndef main():\n    print(1)\n") ==
  some ("B", .unknownVariable "Nope")

-- The parser records the conformances in their order, how they copy, and
-- the printer writes them back.
#guard match parseRaw "struct S(Movable, Copyable):\n    var x: Int\n" with
  | .ok p => p.structs.map (fun sd => (sd.conformances, sd.copying)) ==
      [(["Movable", "Copyable"], .explicit)] && p.roundTrips
  | .error _ => false
#guard match parseRaw "struct S(Copyable, Movable):\n    var x: Int\n" with
  | .ok p => p.structs.map (·.conformances) == [["Copyable", "Movable"]] && p.roundTrips
  | .error _ => false

end MojoGrimoireTest.Check.Conformances
