import MojoGrimoire.Parse.AllocationSource
import MojoGrimoire.Parse.ArcSource
import MojoGrimoire.Parse.AtomicSource
import MojoGrimoire.Parse.DictTypes
import MojoGrimoire.Parse.HashTypes
import MojoGrimoire.Parse.OwnerSource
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
  | some "ArcPointer", [t] => sharedOwnerDecl prog s t
  | some "ArcCell", [t] => sharedCellDecl prog s t
  | some "Layout", [t] => layoutDecl t
  | some "Allocation", [t] => allocationDecl prog t
  | some "ThinAllocation", [t] => thinDecl prog t
  | some "OwnedPointer", [t] => singleOwnerDecl prog s t
  | some "Set", [t] => setDecl prog s t
  | some "Contains", [row, t] => containsDecl prog s row t
  | some "SetLiteral", [.array t n] => setLiteralDecl s t n
  | some "Hasher", [] => hasherDecl
  | some "Atomic", [t] => atomicDecl s t
  | some "SIMD", _ => (VectorTy.ofName? s).bind vectorDecl
  | some "StaticString", [] => staticDecl
  | some "Codepoint", [] => codepointDecl
  | some "TString", _ => templateDecl s
  | some "Hasher", [t] => hashDecl prog s t
  | some "Never", [] => some neverDecl
  | _, _ => none

/-- The types that the declaration of the type named `s` names, `ts` being
its arguments. -/
def libraryParts (s : Name) (ts : List Ty) : List Name :=
  match genericOf? s, ts with
  | some "Dict", [k, v] => dictParts k v
  | some "ArcPointer", [t] => [hasherName, appliedName sharedCell [Print.tyText t]]
  | some "Allocation", [t] => [layoutTy t, thinTy t].map typeName
  | some "ThinAllocation", [t] => [layoutTy t, allocationTy t].map typeName
  | some "Set", [t] => [hasherName, optionalName (Print.tyText t)]
  | some "SetLiteral", [.array t _] => [appliedName "Set" [Print.tyText t]]
  | some "Atomic", [_] => [hasherName]
  | some "Hasher", [t] => hasherName :: (hashPart t).map typeName
  | _, _ => []

end MojoGrimoire.Parse
