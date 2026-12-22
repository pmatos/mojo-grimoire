import MojoGrimoire.Core.Syntax

/-!
The names of the generic types of the standard library that are declared by
a text in the language (#1770, `MojoGrimoire.Parse.libraryStructs`).

Such a type is a struct named by its text, like a type of tuples. No program
can write the ones here: `Hasher[]` is the hasher that a `__hash__` takes,
and `Hasher[T]` holds the functions that give the hash of a `T`.
-/

namespace MojoGrimoire.Core

/-- The name of the generic type `g` applied to the types written `args`. -/
def appliedName (g : Name) (args : List String) : Name := g ++ "[" ++ ", ".intercalate args ++ "]"

/-- The generic type that the name `s` applies, if any: `Hasher` of
`Hasher[Bool]`. -/
def genericOf? (s : Name) : Option Name :=
  if s.endsWith "]" then some (s.takeWhile (· != '[')).toString else none

/-- The generic types that a text of the library declares. -/
def libraryGenerics : List Name := ["Hasher"]

/-- Whether `s` names one of `libraryGenerics` applied to its arguments. -/
def isLibraryName (s : Name) : Bool := s.startsWith "Hasher[" && s.endsWith "]"

/-- The name of the type of the hashers that a `__hash__` takes. -/
def hasherName : Name := "Hasher[]"

end MojoGrimoire.Core
