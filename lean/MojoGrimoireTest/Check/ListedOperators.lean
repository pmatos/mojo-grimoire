import MojoGrimoire.Parse.Subset

/-!
Tests of operators on the names of types and traits (#1596): in the list of traits of
a struct, in a bound, in a constant and in a function
(`tests/sweep/error-places/README.md`, point 12).
-/

namespace MojoGrimoireTest.Check.ListedOperators

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The error of the program `source`, if it is rejected. -/
private def errorOf (source : String) : Option CheckError :=
  match parseSubset source with
  | .error (.rejected r) => some r.error
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok _ => none
  | .error _ => none

/-- The error of a struct with the list of traits `traits`. -/
private def listed (traits : String) : Option CheckError :=
  errorOf s!"trait P:\n    pass\nstruct S({traits}):\n    pass\ndef main():\n    pass\n"

/-- The error of a `main` that prints `e`. -/
private def printed (e : String) : Option CheckError := errorOf s!"def main():\n    print({e})\n"

-- Traits are joined, and a trait has no other operator.
#guard listed "P & Movable" == none
#guard listed "P & Int" matches some (.missingMethod _ "__and__")
#guard listed "P + P" matches some (.missingMethod _ "__add__")
-- A type is no value that has the operator.
#guard listed "Int & P" matches some (.typeMismatch ..)
#guard listed "Bool + P" matches some (.missingMethod _ "__add__")
#guard listed "Int ** P" matches some (.noMatchingMethod "__pow__")
-- A value before the operator has one form of it, or several.
#guard listed "1 & P" matches some (.noMatchingMethod "__and__")
#guard listed "1.5 & P" matches some (.typeMismatch ..)
#guard listed "True & P" matches some (.typeMismatch ..)
-- An entry without an error is a value.
#guard listed "1 + 1" matches some (.valueAsType _)
-- The operands are read from the left, each before the operator.
#guard listed "P & nosuch" == some (.unknownVariable "nosuch")
#guard listed "Int & S" == some (.recursiveStruct "S")
#guard listed "Set & P" == some (.unknownVariable "Set")
#guard listed "P in Movable" matches some (.missingMethod _ "__contains__")
-- A second `not` is wrong by itself.
#guard listed "not not Deinitable" matches some (.traitConformance ..)

-- The same holds in a bound and in a function.
#guard errorOf "struct S[T: Copyable & Int]:\n    pass\ndef main():\n    pass\n" matches some (.missingMethod _ "__and__")
#guard printed "1 in Int" matches some (.typeMismatch ..)
#guard printed "1 in Bool" matches some (.missingMethod _ "__contains__")
#guard printed "Optional[Int] == 1" matches some (.noMatchingMethod "__eq__")
#guard printed "1.5 & \"a\"" matches some (.typeMismatch ..)
#guard printed "1 @ \"a\"" matches some (.missingMethod _ "__matmul__")

-- The name that a declaration keeps for an entry gives its parts back.
#guard operatorEntry? (operatorEntry ["x"] ["=P", "=x", "!__and__"] "P & x") ==
  some (["x"], ["=P", "=x", "!__and__"], "P & x")
#guard [ListedPart.name "x", .applied "List", .literal "Int", .member "m", .unary "__neg__", .binary "__add__"].all
  fun p => listedPart? p.spelled == some p

end MojoGrimoireTest.Check.ListedOperators
