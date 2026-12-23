import MojoGrimoire.Check.Members
import MojoGrimoire.Check.Errors
import MojoGrimoire.Core.TypeValue

/-!
The names that stand for a value with no variable of the name in scope: those
of types, of modules and of overloaded functions (#1597).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the name `x`, with no variable in scope, names a type or a module,
whose value has a type of its own (`typeValueName`). -/
def namesType (prog : Program) (x : Name) : Bool :=
  (findStruct prog x).isSome || isModuleName x || preludeTypes.contains x && (findFun prog x).isNone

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

end MojoGrimoire.Check
