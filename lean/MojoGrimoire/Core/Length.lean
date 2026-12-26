import MojoGrimoire.Core.Program

/-!
The type of the number of lanes of a vector (#1813).

A `SIMDLength` is an `Int` that names a number of lanes. It has only some of the
operators of an `Int` (`tests/sweep/vector-lengths/README.md`).
-/

namespace MojoGrimoire.Core

/-- The type of the number of lanes of a vector. -/
def lengthTy : Ty := .struct "SIMDLength"

/-- The field of a `SIMDLength` that holds its value. -/
def lengthField : Name := "_lanes"

/-- The method that gives the value of a `SIMDLength` that no place holds. Its
name starts as those that the language calls, since conversions call it. -/
def lengthToInt : Name := "__as_int"

/-- Whether the struct `sd` is the one of the library
(`MojoGrimoire.Parse.lengthSource`), not one that a program declares. -/
def isLibraryLength (sd : StructDecl) : Bool := sd.name == "SIMDLength" && sd.fields == [(lengthField, .int)]

/-- The operators that two values of `SIMDLength` have. -/
def lengthOperators : List BinOp :=
  [.add, .sub, .mul, .floorDiv, .div, .pow, .bitAnd, .shiftRight, .eq, .ne, .lt, .le, .gt, .ge]

end MojoGrimoire.Core
