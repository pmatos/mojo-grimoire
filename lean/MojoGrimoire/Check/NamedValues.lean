import MojoGrimoire.Check.Members
import MojoGrimoire.Check.Errors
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

/-- The parameters of the generic types of the prelude that programs name most. -/
def genericParameters : List (Name × List Name) :=
  [("List", ["T"]), ("Array", ["T", "length"]), ("Optional", ["T"]), ("Dict", ["K", "V"]),
   ("Span", ["T", "origin", "mut"]), ("Pointer", ["T", "origin", "address_space"]),
   ("SIMD", ["dtype", "length"])]

/-- The error of the member `m` of the type named `x` when that type lacks it
(`lackedMember`): a struct of the program, or a type of the prelude, none of
whose members is a value here. The members of a trait belong to the types that have
it, and none is one of its name. A subscript (`typeSubscript`) gives a type its
parameters, which these have none of; a trait takes none at all (#1597). A
function has no members and no parameters either, and one of several of a name
is `ambiguousCall`. -/
def lackedError? (prog : Program) (x m : Name) : Option CheckError :=
  if isModuleName x then some (if m == typeSubscript then .notAList (.struct x) else .unknownAttribute x m)
  else if (findFun prog x).isSome then
    some (if overloadedFun prog x then .ambiguousCall x
      else if m == typeSubscript then .arityMismatch x 0 1 else .unknownAttribute x m)
  else if m == typeSubscript then
    if (findStruct prog x).any (·.trait) then some (.notAList (.struct x))
    else if (findStruct prog x).isSome || namedTy x != .struct x
    then some (.arityMismatch x 0 1) else none
  else match findStruct prog x with
  | some sd => if hasMember sd m then none else some (lackedMember x m)
  | none =>
    -- A parameter that nothing gives has no value.
    if (genericParameters.lookup x).any (·.contains m) then some (.arityMismatch x 1 0)
    else if (preludeTypes ++ preludeTraits ++ preludeFunctions ++ preludeGenerics.filter (· != "List")).contains x then
      some (.unknownAttribute x m)
    else none

end MojoGrimoire.Check
