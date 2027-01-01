import MojoGrimoire.Check.HashCalls

/-!
The operations on libraries that a program opens while it runs (#2506). No
program can write their names: only the library's `OwnedDLHandle` calls them
(`MojoGrimoire.Parse.dynamicSource`). A library is given by the word by which C
names it.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The signature of the callee `f` when it is an operation of this file. -/
def dynamicSig (f : Name) : Option Signature :=
  match f with
  | "$libraryOpen" => some (readingSig [.string, .int] .int)
  | "$libraryHas" => some (readingSig [.int, .string] .bool)
  | "$librarySymbol" => some (readingSig [.int, .string] .int)
  | "$libraryClose" => some (readingSig [.int] .noneType)
  | _ => none

end MojoGrimoire.Check
