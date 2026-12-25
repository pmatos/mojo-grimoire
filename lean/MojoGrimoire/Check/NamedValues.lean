import MojoGrimoire.Check.Members
import MojoGrimoire.Check.Errors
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

/-- The error of the member `m` of the type named `x` when that type lacks it
(`lackedMember`): a struct of the program, or a type of the prelude, none of
whose members is a value here. A subscript (`typeSubscript`) gives a type its
parameters, which these have none of; a trait takes none at all (#1597). A
function has no members and no parameters either, one of the library too, and
one of several of a name is `ambiguousCall`. -/
def lackedError? (prog : Program) (x m : Name) : Option CheckError :=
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
    if (findStruct prog x).any (·.trait) || namesPreludeTrait prog x then some (.notAList (.struct x))
    else if (findStruct prog x).isSome || namedTy x != .struct x
    then some (.arityMismatch x 0 1) else none
  else match findStruct prog x with
  | some sd => if hasMember sd m then none else some (lackedMember x m)
  | none => if preludeTypes.contains x || preludeFunctions.contains x || namesGeneric prog x || namesPreludeTrait prog x then
      some (.unknownAttribute x m) else none
where
  /-- How many methods the callee `f` names, if it names any, and their name. -/
  methodsCalled (f : Name) : Option (Nat × Name) := do
    let (s, m, _) ← calleeMethod f
    let sd ← findStruct prog s
    let n := sd.methods.countP (baseName ·.name == m)
    guard (n > 0)
    return (n, m)

end MojoGrimoire.Check
