import MojoGrimoire.Parse.DictTypes
import MojoGrimoire.Parse.HashTypes

/-!
The declarations of the generic types of the standard library that a text
gives (#1770, `MojoGrimoire.Core.libraryGenerics`), one for each list of
arguments that a program applies the type to.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type `Never`: a struct that nothing can make a value of. -/
def neverDecl : StructDecl :=
  { name := neverName, fields := [], copying := .none, fieldwiseInit := false, init := none, deinit := none,
    methods := [], conformances := ["Movable", "Deinitable"] }

/-- The declaration of the type named `s`, the generic type of
`MojoGrimoire.Core.libraryGenerics` applied to `ts`. -/
def libraryDecl (prog : Program) (s : Name) (ts : List Ty) : Option StructDecl :=
  match genericOf? s, ts with
  | some "Dict", [k, v] => dictDecl prog s k v
  | some "DictEntry", [k, v] => entryDecl prog s k v
  | some "Hasher", [] => hasherDecl
  | some "Hasher", [t] => hashDecl prog s t
  | some "Never", [] => some neverDecl
  | _, _ => none

/-- The types that the declaration of the type named `s` names, `ts` being
its arguments. -/
def libraryParts (s : Name) (ts : List Ty) : List Name :=
  match genericOf? s, ts with
  | some "Dict", [k, v] => dictParts k v
  | some "Hasher", [_] => [hasherName]
  | _, _ => []

end MojoGrimoire.Parse
