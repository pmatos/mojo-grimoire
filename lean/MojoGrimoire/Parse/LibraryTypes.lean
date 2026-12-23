import MojoGrimoire.Parse.DictTypes
import MojoGrimoire.Parse.HashTypes
import MojoGrimoire.Parse.TextTypes
import MojoGrimoire.Parse.VectorTypes

/-!
The declarations of the generic types of the standard library that a text
gives (#1770, `MojoGrimoire.Core.libraryGenerics`), one for each list of
arguments that a program applies the type to. The types of vectors are
declared by a text too (#1813).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The declaration of the type of the parameters that take any writer: a type
of which a program knows only that it conforms to `Writer` (#2056). -/
def anyWriter : StructDecl :=
  let methods := (preludeRequirement writerName "Writer").toList
  { name := writerName, fields := [], fieldwiseInit := false, init := none, deinit := none, copying := .none
    methods, conformances := ["Writer"], archetype := true, required := methods.map (·.name) }

/-- The declaration of the type named `s`, the generic type of
`MojoGrimoire.Core.libraryGenerics` applied to `ts`. -/
def libraryDecl (prog : Program) (s : Name) (ts : List Ty) : Option StructDecl :=
  match genericOf? s, ts with
  | some "Dict", [k, v] => dictDecl prog s k v
  | some "DictEntry", [k, v] => entryDecl prog s k v
  | some "Hasher", [] => hasherDecl
  | some "Writer", [] => some anyWriter
  | some "SIMD", _ => (VectorTy.ofName? s).bind vectorDecl
  | some "StaticString", [] => staticDecl
  | some "Hasher", [t] => hashDecl prog s t
  | _, _ => none

/-- The types that the declaration of the type named `s` names, `ts` being
its arguments. -/
def libraryParts (s : Name) (ts : List Ty) : List Name :=
  match genericOf? s, ts with
  | some "Dict", [k, v] => dictParts k v
  | some "Hasher", [_] => [hasherName]
  | _, _ => []

end MojoGrimoire.Parse
