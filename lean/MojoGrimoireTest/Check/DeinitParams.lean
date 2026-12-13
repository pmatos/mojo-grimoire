import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Infer

/-!
Tests of the parameters of methods and destructors (#1019): one at a time,
each one's type is declarable, then `deinit` is on a parameter of `Self`
type only, then its name is new. That comes before the result, the origin,
a destructor's operand count and a redefinition. Each program was probed on
the pinned compiler; recorded ones are under `tests/conformance/order/`.
-/

namespace MojoGrimoireTest.Check.DeinitParams

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The error of the source `struct A` with the members `ms`, or `none` when
the parser or the checker accepts it. -/
private def rejection (ms : List String) : Option (Name × CheckError) :=
  let src := "struct A:\n" ++ "\n".intercalate ms ++ "\n\ndef main():\n    print(1)\n"
  match parse src with
  | .error _ => none
  | .ok p => match checkProgram p with
    | .ok () => none
    | .error r => some (r.decl, r.error)

private def accepted (ms : List String) : Bool :=
  let src := "struct A:\n" ++ "\n".intercalate ms ++ "\n\ndef main():\n    print(1)\n"
  match parse src with
  | .error _ => false
  | .ok p => checkProgram p matches .ok ()

private def method (sig : String) : String := s!"    def {sig}:\n        pass"
private def selfM (ps : String) : String := method s!"m(self, {ps})"
private def del (ps : String) : String := method s!"__deinit__({ps})"

private def invalidM : Option (Name × CheckError) := some ("A.m", .invalidSelf "m")
private def invalidD : Option (Name × CheckError) := some ("A", .invalidSelf "__deinit__")

#guard rejection [selfM "deinit x: Int"] == invalidM
#guard rejection [method "m(mut self, deinit x: Int)"] == invalidM
#guard rejection [selfM "deinit x: Int, x: Int"] == invalidM
#guard rejection [selfM "x: Int, deinit x: Int"] == invalidM
#guard rejection [selfM "x: Int, x: Int, deinit y: Int"] == some ("A.m", .duplicate "x")
#guard rejection [selfM "deinit x: Int, y: Nope"] == invalidM
#guard rejection [selfM "x: Nope, deinit y: Int"] == some ("A.m", .unknownVariable "Nope")
#guard rejection [method "m(self, deinit x: Int) -> Nope"] == invalidM
#guard rejection [method "m(self, deinit x: Int) -> ref [y] Int"] == invalidM
#guard rejection [method "m(self, k: Int, deinit x: Int) -> ref [k] Int"] == invalidM
#guard rejection [method "__add__(self, deinit x: Int, y: Int)"] ==
  some ("A.__add__", .invalidSelf "__add__")
#guard rejection [selfM "deinit x: Int", selfM "deinit x: Int"] == invalidM
-- The walk also orders errors that involve no `deinit`.
#guard rejection [selfM "x: Nope, y: Int, y: Int"] == some ("A.m", .unknownVariable "Nope")
#guard rejection [selfM "x: Int, x: Nope"] == some ("A.m", .unknownVariable "Nope")
#guard accepted [selfM "deinit o: Self"]
#guard accepted [method "m(deinit self)"]

#guard rejection [del "deinit self, deinit x: Int"] == invalidD
#guard rejection [del "deinit self, x: Int, deinit y: Int"] == invalidD
#guard rejection [del "self, deinit x: Int"] == invalidD
#guard rejection [method "__deinit__(deinit self, deinit x: Int) -> Int"] == invalidD
#guard rejection [del "deinit self, deinit x: Int, y: Nope"] == invalidD
#guard rejection [del "deinit self", del "deinit self, deinit x: Int"] == invalidD
#guard rejection [del "deinit self, deinit o: Self"] ==
  some ("A", .arityMismatch "__deinit__" 1 2)
#guard rejection [del "deinit self, x: Nope, deinit y: Int"] ==
  some ("A", .unknownVariable "Nope")
#guard rejection [del "deinit self, x: Int, x: Int, deinit y: Int"] == some ("A", .duplicate "x")
#guard rejection [del "self, x: Int, x: Int"] == some ("A", .duplicate "x")
#guard rejection [del "self, x: Nope"] == some ("A", .unknownVariable "Nope")
#guard rejection [del "deinit self: Nope"] == some ("A", .unknownVariable "Nope")

end MojoGrimoireTest.Check.DeinitParams
