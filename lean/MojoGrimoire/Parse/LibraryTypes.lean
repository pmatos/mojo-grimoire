import MojoGrimoire.Parse.AllocationSource
import MojoGrimoire.Parse.ArcSource
import MojoGrimoire.Parse.AtomicSource
import MojoGrimoire.Parse.DequeTypes
import MojoGrimoire.Parse.DictTypes
import MojoGrimoire.Parse.ErrorSource
import MojoGrimoire.Parse.HashTypes
import MojoGrimoire.Parse.IteratorTypes
import MojoGrimoire.Parse.MaybeSource
import MojoGrimoire.Parse.OwnerSource
import MojoGrimoire.Parse.StaticTupleTypes
import MojoGrimoire.Parse.TextTypes
import MojoGrimoire.Parse.VariantTypes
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

/-- The type `Never`: a struct that nothing can make a value of. -/
def neverDecl : StructDecl :=
  { name := neverName, fields := [], copying := .none, fieldwiseInit := false, init := none, deinit := none,
    methods := [], conformances := neverTraits }

/-- Whether `s` is the name of a type of the library with brackets that hold no type. -/
def hasNoTypes (s : Name) : Bool :=
  [hasherName, anyHasherName, writerName, neverName, staticName, codepointName, emptyDictName, "Variant[]"].contains s || isVectorName s || isTemplateName s

/-- The declaration of the type named `s`, the generic type of
`MojoGrimoire.Core.libraryGenerics` applied to `ts`. An error names the first
of these `held`. -/
def libraryDecl (prog : Program) (s : Name) (ts : List Ty) (held : String) : Option StructDecl :=
  match genericOf? s, ts with
  | some "Dict", [k, v] => dictDecl prog s k v held
  | some "Dict", [k, v, b] => dictDecl prog s k v held >>= hashedBy k b (hashable prog v)
  | some "Set", [k, b] => setDecl prog s k held >>= hashedBy k b false
  | some "Counter", [k, b] => counterDecl prog s k held >>= hashedBy k b false
  | some "SetLiteral", [.array t n, b] => setLiteralDecl s t n [b]
  | some "CounterLiteral", [.array k n, b] => counterLiteralDecl s k n [b]
  | some "Hasher", [t, own] => ownHashDecl s t own
  | some "DefaultHashBuilder", [own] => hashBuilderDecl s own
  | some "DictEntry", [k, v] => entryDecl prog s k v
  | some "ArcPointer", [t] => sharedOwnerDecl prog s t
  | some "ArcCell", [t] => sharedCellDecl prog s t
  | some "Layout", [t] => layoutDecl t
  | some "Allocation", [t] => allocationDecl prog t
  | some "StringDict", [v] => keywordDictDecl prog s v
  | some "ThinAllocation", [t] => thinDecl prog t
  | some "OwnedPointer", [t] => singleOwnerDecl prog s t
  | some "MaybeUninit", [t] => maybeDecl prog s t
  | some "Set", [t] => setDecl prog s t held
  | some "Contains", [row, t] => containsDecl prog s row t
  | some "SetLiteral", [.array t n] => setLiteralDecl s t n
  | some "Variant", ts => variantDecl prog s ts
  | some "StaticTuple", [t, n] => (typeNumber? n).bind (staticTupleDecl prog s t)
  | some "IndexList", _ => (indexType? s).bind fun (n, t) => indexListDecl s n t
  | some "Counter", [k] => counterDecl prog s k held
  | some "Deque", [t] => dequeDecl prog s t
  | some "LinkedList", [t] => linkedListDecl prog s t
  | some "BinaryHeap", [t] => heapDecl s t
  | some "BitSet", [n] => (typeNumber? n).bind (bitSetDecl s)
  | some "CounterLiteral", [.array k n] => counterLiteralDecl s k n
  | some "CountTuple", [k] => countedDecl prog s k
  | some "Hasher", [] => hasherDecl
  | some "SomeHasher", [] => some anyHasher
  | some "Writer", [] => some anyWriter
  | some "Atomic", t :: _ => atomicDecl s t
  | some "SIMD", _ => (VectorTy.ofName? s).bind vectorDecl
  | some "StaticString", [] => staticDecl
  | some "Codepoint", [] => codepointDecl
  | some "TString", _ => templateDecl s
  | some "Hasher", [t] => hashDecl prog s t
  | some "Never", [] => some neverDecl
  | some "EmptyDictError", [] => fromSource [("EmptyDictError", .struct s)] [] (emptyErrorSource "EmptyDictError()")
  | g, ts =>
    if isIteratorTy (.struct s) then iteratorDecl prog s ts else
    match g.filter emptyErrors.contains, ts with
    | some g, [_] =>
      (fromSource [("EmptyDictError", holderTy s)] [] (emptyErrorSource s!"{g}[{held}]()")).map ({ · with name := s })
    | _, _ => none

/-- Whether the types `ts` do not fit the type named `s`, which has no declaration then. -/
def unfitDecl (prog : Program) (s : Name) (ts : List Ty) (held : String) : Bool :=
  (isStaticTupleName s || isIteratorTy (.struct s)) && (libraryDecl prog s ts held).isNone

/-- The types that the declaration of the type named `s` names, `ts` being
its arguments. -/
def libraryParts (s : Name) (ts : List Ty) : List Name :=
  match genericOf? s, ts with
  | some "Dict", [k, v] => dictParts k v
  | some "Dict", [k, v, b] => ((hasherOf? b).map (ownHashName k)).toList ++ dictParts k v
  | some "Set", [k, b] => ((hasherOf? b).map (ownHashName k)).toList ++ [hasherName, optionalName (Print.tyText k)]
  | some "Counter", [k, b] => ((hasherOf? b).map (ownHashName k)).toList ++ counterParts k
  | some "SetLiteral", [.array t _, b] => [appliedName "Set" [Print.tyText t, Print.tyText b]]
  | some "CounterLiteral", [.array k _, b] => [appliedName "Counter" [Print.tyText k, Print.tyText b]]
  | some "Hasher", [_, own] => [typeName (namedHasher own)]
  | some "DefaultHashBuilder", [own] => [typeName (namedHasher own)]
  | some "Optional", [t] => [appliedName "EmptyOptionalError" [Print.tyText t]]
  | some "ArcPointer", [t] => [anyHasherName, appliedName sharedCell [Print.tyText t]]
  | some "Allocation", [t] => [layoutTy t, thinTy t].map typeName
  | some "ThinAllocation", [t] => [layoutTy t, allocationTy t].map typeName
  | some "StringDict", [v] => dictParts .string v
  | some "Set", [t] => [hasherName, optionalName (Print.tyText t)]
  | some "SetLiteral", [.array t _] => [appliedName "Set" [Print.tyText t]]
  | some "IndexList", _ => ((indexType? s).map fun (n, _) => staticTupleName "Int" n).toList
  | some "Counter", [k] => counterParts k
  | some "LinkedList", [t] => [optionalName (Print.tyText t)]
  | some "CounterLiteral", [.array k _] => [appliedName "Counter" [Print.tyText k]]
  | some "CountTuple", [k] => [heldCountName k]
  | some "Atomic", _ => [hasherName]
  | some "Hasher", [t] => hasherName :: anyHasherName :: (hashPart t).map typeName
  -- What it makes of an `Optional` that it is given.
  | some "_ZipIterator", ts => (ts.filterMap borrowedIterator?).map typeName
  | _, _ => []

end MojoGrimoire.Parse
