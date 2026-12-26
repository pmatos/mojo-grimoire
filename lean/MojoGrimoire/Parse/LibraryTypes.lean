import MojoGrimoire.Parse.AllocationSource
import MojoGrimoire.Parse.ArcSource
import MojoGrimoire.Parse.AtomicSource
import MojoGrimoire.Parse.DequeTypes
import MojoGrimoire.Parse.DictTypes
import MojoGrimoire.Parse.ErrorSource
import MojoGrimoire.Parse.HashTypes
import MojoGrimoire.Parse.IteratorTypes
import MojoGrimoire.Parse.ManagedMemory
import MojoGrimoire.Parse.MaybeSource
import MojoGrimoire.Parse.NoneSource
import MojoGrimoire.Parse.OwnerSource
import MojoGrimoire.Parse.StaticTupleTypes
import MojoGrimoire.Parse.TemplateTypes
import MojoGrimoire.Parse.TextTypes
import MojoGrimoire.Parse.TurnedValues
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
  [hasherName, anyHasherName, writerName, neverName, staticName, codepointName, noneTypeName, emptyDictName, "Variant[]"].contains s || isVectorName s

/-- The struct, named `s`, that gives the hash of a value of the type `t` by a hasher
of the type `own`. -/
def ownHashDecl (prog : Program) (s : Name) (t own : Ty) : Option StructDecl :=
  holdingSource prog s [("K", t), ("HashOf", holderTy s), ("Own", namedHasher own)] [] ownHashSource

/-- The struct, named `s`, whose static method gives the hash of a value of
the type `t`. -/
def hashDecl (prog : Program) (s : Name) (t : Ty) : Option StructDecl :=
  holdingSource prog s [("K", t), ("HashOf", holderTy s), ("Hasher", .struct hasherName), ("AnyHasher", .struct anyHasherName)]
    [("BODY", hashParts prog t)] hashSource

/-- The declaration of the type named `s`, the generic type of
`MojoGrimoire.Core.libraryGenerics` applied to `ts`. An error names the first
of these `held`. -/
def libraryDecl (prog : Program) (s : Name) (ts : List Ty) (held : String) : Option StructDecl :=
  match genericOf? s, ts with
  | some "Dict", [k, v] => dictDecl prog s k v held
  | some "Dict", [k, v, b] => dictDecl prog s k v held >>= hashedBy prog k b (hashable prog v)
  | some "Set", [k, b] => setDecl prog s k held >>= hashedBy prog k b false
  | some "Counter", [k, b] => counterDecl prog s k held >>= hashedBy prog k b false
  | some "SetLiteral", [.array t n, b] => setLiteralDecl prog s t n [b]
  | some "CounterLiteral", [.array k n, b] => counterLiteralDecl s k n [b]
  | some "Hasher", [t, own] => ownHashDecl prog s t own
  | some "DefaultHashBuilder", [own] => hashBuilderDecl s own
  | some "DictEntry", [k, v] => entryDecl prog s k v
  | some "ArcPointer", [t] => sharedOwnerDecl prog s t
  | some "ArcCell", [t] => sharedCellDecl prog s t
  | some "Layout", [t] => layoutDecl t
  | some "Allocation", [t] => ownMemoryDecl prog t
  | some "ManagedAllocation", [t] => managedDecl prog t
  | some "StringDict", [v] => keywordDictDecl prog s v
  | some "ThinAllocation", [t] => thinDecl prog t
  | some "OwnedPointer", [t] => singleOwnerDecl prog s t
  | some "MaybeUninit", [t] => maybeDecl prog s t
  | some "Set", [t] => setDecl prog s t held
  | some "Contains", [row, t] => containsDecl prog s row t
  | some "SetLiteral", [.array t n] => setLiteralDecl prog s t n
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
  | some "NoneType", [] => noneDecl s
  | some "_TString", _ :: ts => valueTemplateDecl s ts
  | some "Hasher", [t] => hashDecl prog s t
  | some "Never", [] => some neverDecl
  | some "TurnedCall", [t@(.fn ps r _)] => some (turnedStruct s t ps r)
  | some "EmptyDictError", [] => fromSource [("EmptyDictError", .struct s)] [] (emptyErrorSource "EmptyDictError()")
  | g, ts =>
    if isIteratorTy (.struct s) then iteratorDecl prog s ts else
    match g.filter emptyErrors.contains, ts with
    | some g, [_] =>
      holdingSource prog s [("EmptyDictError", holderTy s)] [] (emptyErrorSource s!"{g}[{held}]()")
    | _, _ => none

/-- Whether the types `ts` do not fit the type named `s`, which has no declaration then. -/
def unfitDecl (prog : Program) (s : Name) (ts : List Ty) (held : String) : Bool :=
  (isStaticTupleName s || isIteratorTy (.struct s)) && (libraryDecl prog s ts held).isNone

/-- The types that the declaration of the type named `s` names, `ts` being
its arguments. -/
def libraryParts (s : Name) (ts : List Ty) : List Name :=
  match genericOf? s, ts with
  | some "Dict", [k, v] => dictParts k v
  | some "Dict", [k, v, b] => ((hasherOf? b).map (ownHashName (hashedTy k))).toList ++ dictParts k v
  | some "Set", [k, b] => ((hasherOf? b).map (ownHashName (hashedTy k))).toList ++ [hasherName, typeName (optionalOf k)]
  | some "Counter", [k, b] => ((hasherOf? b).map (ownHashName (hashedTy k))).toList ++ counterParts k
  | some "SetLiteral", [.array t _, b] => [typeName (holdingTy (appliedName "Set") [t, b])]
  | some "CounterLiteral", [.array k _, b] => [appliedName "Counter" [Print.tyText k, Print.tyText b]]
  | some "Hasher", [_, own] => [typeName (namedHasher own)]
  | some "DefaultHashBuilder", [own] => [typeName (namedHasher own)]
  | some "Optional", [t] => [appliedName "EmptyOptionalError" [Print.tyText t]]
  | some "ArcPointer", [t] => [anyHasherName, appliedName sharedCell [Print.tyText t]]
  | some "Allocation", [t] => [layoutTy t, thinTy t, managedTy t].map typeName
  | some "ManagedAllocation", [t] => [layoutTy t, allocationTy t].map typeName
  | some "ThinAllocation", [t] => [layoutTy t, allocationTy t].map typeName
  | some "StringDict", [v] => dictParts .string v
  | some "Set", [t] => [hasherName, typeName (optionalOf t)]
  | some "SetLiteral", [.array t _] => [typeName (holdingTy (appliedName "Set") [t])]
  | some "IndexList", _ => ((indexType? s).map fun (n, _) => staticTupleName "Int" n).toList
  | some "Counter", [k] => counterParts k
  | some "LinkedList", [t] => [optionalName (Print.tyText t)]
  | some "CounterLiteral", [.array k _] => [appliedName "Counter" [Print.tyText k]]
  | some "CountTuple", [k] => [heldCountName k]
  | some "Atomic", _ => [hasherName]
  | some "Hasher", [_] => [hasherName, anyHasherName]
  -- What it makes of an `Optional` that it is given.
  | some "_ZipIterator", ts => (ts.filterMap borrowedIterator?).map typeName
  | _, _ => []

end MojoGrimoire.Parse
