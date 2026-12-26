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

/-- The declarations `pre`, then `struct S(Nope)` with one `Int` field, and
`main` that prints `1`. -/
private def sigThenS (pre : String) : String :=
  pre ++ "\n\n\nstruct S(Nope):\n    var x: Int\n\n\ndef main():\n    print(1)\n"

-- A conformance of no prelude trait is `unknownVariable` at the struct.
#guard rejection (structOf ["Nope"]) == some ("S", .unknownVariable "Nope")
#guard rejection (structOf ["Movable", "Nope"]) == some ("S", .unknownVariable "Nope")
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

-- Every prelude trait is read as a trait. Comparable requires strict order
-- (#194), and Sized, Boolable and the other traits of one method that method
-- (#1333, #2047). Other missing requirements remain #857's.
#guard preludeTraits.all fun t =>
  if t == "Comparable" || (preludeRequirement "S" t).isSome then rejection (structOf [t]) == some ("S", .traitConformance "S" t)
  else accepted (structOf [t])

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
-- A signature that names a struct declared after it checks the struct's
-- conformances there, under any convention and at any depth, before the
-- rest of that parameter and before the origin.
#guard rejection (sigThenS "def f(imm n: Int, s: S) -> ref [n] Int:\n    return n") ==
  some ("S", .unknownVariable "Nope")
#guard rejection (sigThenS "def f(imm n: Int, deinit s: S) -> ref [n] Int:\n    return n") ==
  some ("S", .unknownVariable "Nope")
#guard rejection (sigThenS "def f(x: Int, x: S):\n    pass") == some ("S", .unknownVariable "Nope")
#guard rejection (sigThenS "def f(s: S, x: Nope2):\n    pass") == some ("S", .unknownVariable "Nope")
#guard (rejection (sigThenS "def f(x: Nope2, s: S):\n    pass")).map (·.1) == some "f"
#guard rejection (sigThenS "def f(mut x: List[S]):\n    pass\n\n\ndef g():\n    print(nope)") ==
  some ("S", .unknownVariable "Nope")
#guard rejection (sigThenS "def f(imm n: Int, s: S) -> ref [m] Int:\n    return n") ==
  some ("S", .unknownVariable "Nope")
#guard rejection (sigThenS "def f(imm n: Int) -> ref [n] S:\n    return n") ==
  some ("S", .unknownVariable "Nope")
#guard rejection (sigThenS "def f(s: S) -> Nope2:\n    pass") == some ("S", .unknownVariable "Nope")
#guard rejection (sigThenS "def f(x: S) -> Int:\n    var y: Bool = 1\n    return 1") ==
  some ("S", .unknownVariable "Nope")
#guard rejection "def main(s: S):\n    pass\n\n\nstruct S(Nope):\n    var x: Int\n" ==
  some ("S", .unknownVariable "Nope")
-- A struct that the signature does not name keeps its conformances until
-- its place, after the origin error: one that a field's name, the body or
-- a later function's signature reaches, or a field's struct.
#guard rejection (sigThenS "def f(imm x: Int) -> ref [x] Int:\n    return x") ==
  some ("f", .escapingReference "f")
#guard rejection (sigThenS ("def f(imm n: Int) -> ref [n] Int:\n    g()\n    return n\n\n\n" ++
  "def g(s: S):\n    pass")) == some ("f", .escapingReference "f")
#guard rejection ("def f(imm n: Int, s: S) -> ref [n] Int:\n    return n\n\n\n" ++
  "struct S:\n    var t: T\n\n\nstruct T(Nope):\n    var x: Int\n\n\ndef main():\n    print(1)\n") ==
  some ("f", .escapingReference "f")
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

-- Empty lists, compositions and comma lists share a representation (#862).
private def readsTraits (text : String) (names : List Name) (copying : Copying)
    (byValue : Bool := false) : Bool :=
  match parseRaw (structOf [text]) with
  | .ok p => p.structs.map (fun sd => (sd.conformances, sd.copying, sd.registerPassable)) ==
      [(names, copying, byValue)] && p.roundTrips
  | .error _ => false

#guard readsTraits "" [] .none
#guard readsTraits "Movable," ["Movable"] .none
#guard readsTraits "Copyable & Movable" ["Copyable", "Movable"] .explicit
#guard readsTraits "(Movable & Copyable), ImplicitlyCopyable"
  ["Movable", "Copyable", "ImplicitlyCopyable"] .implicit
#guard readsTraits "Movable & (Copyable & ImplicitlyCopyable)"
  ["Movable", "Copyable", "ImplicitlyCopyable"] .implicit
#guard readsTraits "Movable, Copyable & ImplicitlyCopyable,"
  ["Movable", "Copyable", "ImplicitlyCopyable"] .implicit
#guard readsTraits "Movable & Movable" ["Movable", "Movable"] .none
#guard readsTraits "TrivialRegisterPassable & Movable"
  ["TrivialRegisterPassable", "Movable"] .implicit true
#guard rejection (structOf ["Movable & Nope"]) == some ("S", .unknownVariable "Nope")

-- Only the outer list admits commas; a tuple is a value, whatever it holds.
#guard [",", "Movable,,", "Movable &", "& Movable"].all fun cs => !(parseRaw (structOf [cs])).isOk
#guard ["()", "(Movable,)", "(Movable, Copyable)", "(Movable, Nope)"].all fun cs =>
  rejection (structOf [cs]) matches some ("S", .valueAsType _)
#guard (parseRaw "def main():\n    print(1 & 2)\n").isOk

end MojoGrimoireTest.Check.Conformances
