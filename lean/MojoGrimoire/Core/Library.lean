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

/-- The name of the function `g` of the prelude for arguments of the types
written `args` (#1824), which no program can write. A text of the library
declares each one that a program calls. -/
def functionName (g : Name) (args : List String) : Name := appliedName ("$" ++ g) args

/-- The functions of the prelude that a text of the library declares, one
declaration for each list of types of their arguments. -/
def libraryFunctions : List Name :=
  ["min", "max", "abs", "round", "divmod", "pow", "swap", "any", "all", "hex", "bin", "oct",
   "repr", "sort", "chr"]

/-- The functions that the texts of `libraryFunctions` call, which no
program can name. -/
def libraryHelpers : List Name := ["sort_part", "sort_less", "sort_swap"]

/-- The function of `libraryFunctions` or `libraryHelpers` that `f` names, with the text of the
types of its arguments, if it is one (`functionName`). -/
def libraryFunction? (f : Name) : Option (Name × String) := do
  guard (f.startsWith "$")
  let g := ((← genericOf? f).drop 1).toString
  guard (libraryFunctions.contains g || libraryHelpers.contains g)
  pure (g, ((f.drop (g.length + 2)).dropEnd 1).toString)

end MojoGrimoire.Core
