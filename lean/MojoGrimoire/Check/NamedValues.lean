import MojoGrimoire.Check.Members
import MojoGrimoire.Check.MemberKinds
import MojoGrimoire.Core.Slice
import MojoGrimoire.Core.TypeValue
import MojoGrimoire.Check.LibraryFunctions

/-!
The names that stand for a value with no variable of the name in scope: those
of types, of modules and of overloaded functions, and the members that such a
name lacks (#1597).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the name `x`, with no variable in scope, names a type or a module,
whose value has a type of its own (`typeValueName`). -/
def namesType (prog : Program) (x : Name) : Bool :=
  (findStruct prog x).isSome || isModuleName x || preludeTypes.contains x && (findFun prog x).isNone

/-- Whether the name `x`, with no variable in scope, names a generic type of the
library that needs no import, or one of its traits, whose value has a type of its
own too. -/
def namesGeneric (prog : Program) (x : Name) : Bool :=
  (x == "List" || preludeGenerics.contains x && x != "reflect") &&
    (findStruct prog x).isNone && (findFun prog x).isNone

/-- Whether the name `x` is that of a generic type of the library that the program
imports. -/
def importsGeneric (prog : Program) (x : Name) : Bool :=
  prog.imported.contains x && (collectionGenerics ++ ["ArcPointer", "Atomic", "OwnedPointer", "Variant"]).contains x

/-- Whether the name `x`, with nothing of the program in scope, names a trait of
the prelude. -/
def namesPreludeTrait (prog : Program) (x : Name) : Bool :=
  preludeTraits.contains x && (findStruct prog x).isNone && (findFun prog x).isNone

/-- Whether the program declares several functions named `x`, so that the name
alone does not say which one it is. -/
def overloadedFun (prog : Program) (x : Name) : Bool := (findFun prog (overloadName x 1)).isSome

/-- The error of a `for` over a value of the type written `s`, which has no
`__iter__` (`missingIter`): the name of a type that has one is no value of that
type, a mismatch of the method's `self`. -/
def missingIterError (prog : Program) (s : Name) : CheckError :=
  match typeValueOf? (.struct s) with
  | some (.struct x) =>
    if (libraryMethods x).contains "__iter__" then .noMatchingMethod "__iter__"
    else if (findStruct prog x).any fun sd => (findMethod sd "__iter__").isSome then .typeMismatch (.struct x) (.struct s)
    else .missingMethod (.struct s) "__iter__"
  | some u => if u == .string then .typeMismatch u (.struct s) else .missingMethod (.struct s) "__iter__"
  | none => .missingMethod (.struct s) "__iter__"

/-- The error of a call of the library's function `f`, which the program imports,
with arguments that it does not take. -/
def importedMisfit? (prog : Program) (f : Name) : Option CheckError :=
  if importsSeveral prog f then some (.noMatchingInit .unknown)
  else if importsSingle prog f then some (.arityMismatch f 0 1) else none

/-- What stands for a member in the subscript of the name of a type. -/
def typeSubscript : Name := "[]"

/-- The parameters of the generic types of the prelude that programs name most,
but those whose members are known (`openTypes`). -/
def genericParameters : List (Name × List Name) :=
  [("List", ["T"]), ("Dict", ["K", "V"]), ("Span", ["T", "origin", "mut"]),
   ("Pointer", ["T", "origin", "address_space"])]

/-- The generic types of the library whose members are not known here, but `List`,
some of whose methods are values. A file that does not import one of the last ones
has another name in its place. -/
def unlistedGenerics : List Name :=
  (preludeGenerics.filter fun x => x != "List" && !openTypes.contains x) ++ collectionGenerics ++
    ["ArcPointer", "Atomic", "DictEntry", "OwnedPointer", "StringDict", "Variant"]

/-- The error of the member `m` of the type named `x` when that type lacks it
(`lackedMember`): a struct of the program, or a type of the prelude, whose
members are values only where nothing assigns to them (`typeMemberError?`). No
assignment changes a flag that every struct has (`triviallyFlags`). A subscript
(`typeSubscript`) gives a type its parameters, which these have none of, but some
origins, which take theirs by name; a trait takes none at all (#1597). A function
has no members and no parameters either, one of the library too, and one of
several of a name is `ambiguousCall`. A parameter of a generic type
has no value while nothing gives it one (`genericParameters`). Any other member of
`AddressSpace` is one that its machine lacks, a constraint. A slice gives parameters
as an index does. -/
def lackedError? (prog : Program) (x m : Name) : Option CheckError :=
  let m := if (sliceOf m).isSome then typeSubscript else m
  if isAmbiguousName x then some (.ambiguousCall (markedBaseName x))
  else if importsSeveral prog x then some (.ambiguousCall x)
  else if isModuleName x then some (if m == typeSubscript then .notAList (.struct x) else .unknownAttribute x m)
  else if let some (n, method) := methodsCalled x then
    some (if n > 1 then .ambiguousCall method else .arityMismatch x 0 1)
  else if (findFun prog x).isSome || (decodeInstance x).any (fun (g, _) => (findFun prog g).isSome) then
    some (if overloadedFun prog x then .ambiguousCall x
      else if m == typeSubscript then .arityMismatch x 0 1 else .unknownAttribute x m)
  else if importsSingle prog x then some (if m == typeSubscript then .arityMismatch x 0 1 else .unknownAttribute x m)
  else if m == typeSubscript then
    if nameKind prog x == .trait then some (.notAList (.struct x))
    else if (findStruct prog x).isSome || preludeTypes.contains x && x != "Never" || openOrigins.contains x
    then some (.arityMismatch x 0 1) else none
  else match (findStruct prog x).filter (!isLibraryDType ·) with
  | some sd =>
    if !hasMember sd m then
      some (if x == "AddressSpace" && prog.imported.contains x then .violatedConstraint (.struct x) m else lackedMember x m)
    else if triviallyFlags.contains m && (fieldTy sd m).isNone then some (.immutablePlace (.field (.var x) m))
    else none
  | none => if x == "String" && m == "__len__" then some .ambiguousStringLength else match typeMemberError? prog x m with
    | some e => some e
    | none =>
      if (genericParameters.lookup x).any (·.contains m) then some (.arityMismatch x 1 0)
      else if (preludeFunctions ++ unlistedGenerics).contains x || (typeKind? prog x m).isNone && (namesGeneric prog x || importsGeneric prog x) ||
        namesPreludeTrait prog x then
        some (.unknownAttribute x m) else none
where
  /-- How many methods the callee `f` names, if it names any, and their name. -/
  methodsCalled (f : Name) : Option (Nat × Name) := do
    let (s, m, _) ← calleeMethod f
    let sd ← findStruct prog s
    let n := sd.methods.countP (baseName ·.name == m)
    guard (n > 0)
    return (n, m)

/-- The error of the member `m` of a member of the type named `x`, or of its
subscript, where the type gives `inner` alone: a method has no members, and a
constant of a `DType` no subscript. -/
def lackedPart? (prog : Program) (x inner m : Name) : Option CheckError :=
  if x == "String" && inner == "__len__" then lackedError? prog x inner else match if (findStruct prog x).any (!isLibraryDType ·) then none else typeKind? prog x inner with
  | some k =>
    if k.isMethod then some (if m == typeSubscript then .arityMismatch inner 0 1 else .unknownAttribute inner m)
    else if m == typeSubscript then
      if lacksParameters x k then some (.arityMismatch x 1 0) else if k == .constant then some (.notAList (namedTy x)) else none
    else none
  | none => none

/-- The error of an assignment to the member `m` of the name `x` of a type of the
library, or to a subscript of it when `inner`. A method is not read first, so nothing
says that it takes no subscript; `String.__len__` alone is an error to name with one. -/
def lackedTarget? (prog : Program) (x m : Name) (inner : Bool) : Option CheckError :=
  match if (findStruct prog x).any (!isLibraryDType ·) then none else typeKind? prog x m with
  | some k =>
    if x == "String" && m == "__len__" then some (if inner then .ambiguousStringLength else .immutablePlace (.field (.var x) m))
    else if inner && (k.isMethod || k == .field) then typeMemberError? prog x m else none
  | none => none

/-- The error of the call `x.m()` on the name of a type, if the type lacks the
member `m`, or has it for a value only (`typeCallError?`). -/
def lackedCall? (prog : Program) (x m : Name) : Option CheckError :=
  if (findStruct prog x).any (!isLibraryDType ·) || (findFun prog x).isSome || (typeKind? prog x m).isNone then lackedError? prog x m
  else typeCallError? prog x m

end MojoGrimoire.Check
