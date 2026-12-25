import MojoGrimoire.Check.Members
import MojoGrimoire.Check.MemberKinds
import MojoGrimoire.Core.TypeValue

/-!
The names that stand for a value with no variable of the name in scope: those
of types, of modules and of overloaded functions, and the members that such a
name lacks (#1597).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the name `x`, with no variable in scope, names a type or a module,
whose value has a type of its own (`typeValueName`). A generic type without its
parameters is a value too. -/
def namesType (prog : Program) (x : Name) : Bool :=
  (findStruct prog x).isSome || isModuleName x ||
    (preludeTypes.contains x || preludeGenerics.contains x) && (findFun prog x).isNone

/-- Whether the program declares several functions named `x`, so that the name
alone does not say which one it is. -/
def overloadedFun (prog : Program) (x : Name) : Bool := (findFun prog (overloadName x 1)).isSome

/-- The error of a `for` over a value of the type written `s`, which has no
`__iter__` (`missingIter`): the name of a type that has one is no value of that
type, a mismatch of the method's `self`. -/
def missingIterError (prog : Program) (s : Name) : CheckError :=
  match typeValueOf? (.struct s) with
  | some u => if u == .string || (match u with
      | .struct x => (findStruct prog x).any fun sd => (findMethod sd "__iter__").isSome
      | _ => false)
    then .typeMismatch u (.struct s) else .missingMethod (.struct s) "__iter__"
  | none => .missingMethod (.struct s) "__iter__"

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
has no members and no parameters either, and one of several of a name is
`ambiguousCall`. A parameter of a generic type
has no value while nothing gives it one (`genericParameters`). Any other member of
`AddressSpace` is one that its machine lacks, a constraint. -/
def lackedError? (prog : Program) (x m : Name) : Option CheckError :=
  if isModuleName x then some (if m == typeSubscript then .notAList (.struct x) else .unknownAttribute x m)
  else if (findFun prog x).isSome then
    some (if overloadedFun prog x then .ambiguousCall x
      else if m == typeSubscript then .arityMismatch x 0 1 else .unknownAttribute x m)
  else if m == typeSubscript then
    if (findStruct prog x).any (·.trait) then some (.notAList (.struct x))
    else if (findStruct prog x).isSome || preludeTypes.contains x && x != "Never" || openOrigins.contains x
    then some (.arityMismatch x 0 1) else none
  else match (findStruct prog x).filter (!isLibraryDType ·) with
  | some sd =>
    if !hasMember sd m then
      some (if x == "AddressSpace" && prog.imported.contains x then .violatedConstraint (.struct x) m else lackedMember x m)
    else if triviallyFlags.contains m && (fieldTy sd m).isNone then some (.immutablePlace (.field (.var x) m))
    else none
  | none => typeMemberError? prog x m <|>
    if (genericParameters.lookup x).any (·.contains m) then some (.arityMismatch x 1 0)
    else if (preludeFunctions ++ unlistedGenerics).contains x then some (.unknownAttribute x m)
    else none

/-- The error of the member `m` of a member of the type named `x`, or of its
subscript, where the type gives `inner` alone: a method has no members, and a
constant of a `DType` no subscript. -/
def lackedPart? (prog : Program) (x inner m : Name) : Option CheckError :=
  match if (findStruct prog x).any (!isLibraryDType ·) then none else typeKind? prog x inner with
  | some .constant => if m == typeSubscript then some (.notAList (namedTy x)) else none
  | some k => if k.isMethod && m != typeSubscript then some (.unknownAttribute inner m) else none
  | none => none

/-- The error of the call `x.m()` on the name of a type, if the type lacks the
member `m`, or has it for a value only (`typeCallError?`). -/
def lackedCall? (prog : Program) (x m : Name) : Option CheckError :=
  if (findStruct prog x).any (!isLibraryDType ·) || (findFun prog x).isSome || isModuleName x ||
      (preludeFunctions ++ unlistedGenerics).contains x then lackedError? prog x m
  else typeCallError? prog x m

end MojoGrimoire.Check
