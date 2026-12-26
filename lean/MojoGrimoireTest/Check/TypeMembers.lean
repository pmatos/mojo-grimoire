import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the members of a type of the library used without a call, on a value and
on the name of the type (#935, #1036), of the fields that share a name with an
initializer or a destructor (#1431), and of functions that a statement only names
(#1184).
-/

namespace MojoGrimoireTest.Check.TypeMembers

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of the program whose lines are `ls`; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error (.rejected r) => some (.rejected r)
  | .error _ => none

/-- The outcome of a `main` with the lines `body`. -/
private def runMain (body : List String) : Option Outcome :=
  runLines ("def main():" :: body.map ("    " ++ ·))

/-- The error that rejects a `main` with the lines `body`. -/
private def errorOf (body : List String) : Option CheckError :=
  match runMain body with
  | some (.rejected ⟨"main", e⟩) => some e
  | _ => none

-- Each member stands in one table of its type only.
#guard [numberMembers, boolMembers, dtypeMembers, errorMembers, codepointMembers, listMembers, arrayMembers,
    optionalMembers, tupleMembers, stopIterationMembers, sliceMembers, fileMembers].all fun ms =>
  (ms.methods ++ ms.overloaded ++ ms.constrained ++ ms.constants ++ ms.types ++ ms.fields).Nodup

-- On the name of a type, a method is a value that nothing prints or changes.
#guard runMain ["_ = Int.copy", "_ = Bool.__and__", "print(1)"] == some (.finished ["1"])
#guard errorOf ["print(Int.copy)"] matches some (.notPrintable _)
#guard errorOf ["Int.copy.q = 1"] matches some (.unknownAttribute _ "q")
#guard errorOf ["Int.copy()"] matches some (.arityMismatch ..)
#guard errorOf ["ref r = Int.copy"] matches some (.escapingReference _)
#guard ["Int.copy = 1", "Int.MAX = 1", "Int.MAX += 1", "Int.MAX = zz", "len = Int.MAX"].all fun l =>
  errorOf [l] matches some (.immutablePlace _)
#guard errorOf ["Int.MAX()"] matches some (.missingMethod _ "__call__")
#guard errorOf ["_ = Int.zzz"] == some (.unknownAttribute "Int" "zzz")
#guard errorOf ["_ = Sized.__len__"] == some (.unknownAttribute "Sized" "__len__")

-- On a value, a method that is not called is no value, and no constant changes.
#guard errorOf ["var x = 1", "_ = x.clamp"] == some (.unsupportedBoundMethod "clamp")
#guard errorOf ["var x = 1", "_ = x.__round__"] == some (.ambiguousCall "__round__")
#guard errorOf ["var x = 1.5", "_ = x.is_power_of_two"] matches some (.violatedConstraint ..)
#guard errorOf ["var x = 1", "_ = x.is_power_of_two"] == some (.unsupportedBoundMethod "is_power_of_two")
#guard errorOf ["var s = String()", "_ = s.__len__"] == some .ambiguousStringLength
#guard errorOf ["var x = 1", "x.MAX = 2"] matches some (.immutablePlace _)
#guard errorOf ["var x = 1", "_ = x.clamp^"] matches some (.transferFromElement _)

-- An origin is a value too, which a variable may keep.
#guard runMain ["_ = MutAnyOrigin", "print(1)"] == some (.finished ["1"])
#guard errorOf ["print(MutAnyOrigin)"] matches some (.notPrintable _)
#guard errorOf ["_ = MutAnyOrigin()"] matches some (.missingMethod _ "__call__")
#guard runMain ["var o = MutAnyOrigin", "print(1)"] == some (.finished ["1"])

-- `range` is overloaded, so it is no type.
#guard errorOf ["var r: range = range(3)"] == some (.ambiguousCall "range")

/-- The struct `S` with the field `x`, a field named `f`, and `body`. -/
private def withField (f : String) (body : List String) : List String :=
  ["struct S:", "    var x: Int", s!"    var {f}: Int"] ++ body.map ("    " ++ ·) ++ ["def main():", "    print(1)"]

-- A field may not have the name of an initializer or a destructor that the struct
-- declares (#1431). Without one, the name is free.
#guard runLines (withField "__init__" ["def __init__(out self):", "    self.x = 1"]) matches
  some (.rejected ⟨_, .duplicate "__init__"⟩)
#guard runLines (withField "__deinit__" ["def __deinit__(deinit self):", "    pass"]) matches
  some (.rejected ⟨_, .duplicate "__deinit__"⟩)
#guard runLines (withField "__init__" []) == some (.finished ["1"])

/-- A `main` with the lines `body`, beside a function whose list has the wrong length. -/
private def withBad (body : List String) : Option Outcome :=
  runLines (["def bad() -> Int:", "    var k: Int = [1, 2]", "    return k", "def main():"] ++ body.map ("    " ++ ·))

-- A function is instantiated once a variable has it, not where it is only named.
#guard withBad ["_ = bad", "bad", "print(1)"] == some (.finished ["1"])
#guard withBad ["var f = bad", "print(1)"] matches some (.rejected ⟨"bad", _⟩)
-- Its signature is read all the same.
#guard runLines ["def f():", "    _ = g", "def g(a: Nope):", "    pass", "def main():", "    pass"] matches
  some (.rejected ⟨_, .unknownVariable "Nope"⟩)

end MojoGrimoireTest.Check.TypeMembers
