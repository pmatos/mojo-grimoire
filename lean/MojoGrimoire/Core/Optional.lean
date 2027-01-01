import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Dict
import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Syntax
import MojoGrimoire.Core.Pattern
import MojoGrimoire.Core.Slice
import MojoGrimoire.Core.TextView
import MojoGrimoire.Core.Variant
import MojoGrimoire.Core.Vector

/-!
The types of optional values (#1332).

`Optional[T]` holds a value of the type `T`, or nothing. It is a struct
named by the text of the type, like a type of tuples, with one field that
no program can name: a list of at most one element. So what an `Optional`
holds is a place, as an element of a list is, and dies with it.
-/

namespace MojoGrimoire.Core

/-- The name of the type of the optional values of the type written `t`:
`Optional[Int]`. -/
def optionalName (t : String) : Name := "Optional[" ++ t ++ "]"

/-- Whether `s` names a type of optional values (`optionalName`). -/
def isOptionalName (s : Name) : Bool := s.startsWith "Optional[" && (heldStruct s).endsWith "]"

/-- Whether `t` is a type of optional values. -/
def isOptionalTy : Ty → Bool
  | .struct s => isOptionalName s
  | _ => false

/-- Whether `t` is a type of optional values, by its name or as the application that stands for it
before the program declares it. -/
def namesOptional (t : Ty) : Bool :=
  isOptionalTy t || match t with
    | .fn _ r _ => appliedGeneric? r == some "Optional"
    | _ => false

/-- Whether `s` names a type of the prelude applied to its arguments that
the program declares as a struct: one of tuples, of optional values, of
dictionaries, of their pairs, of sets or of hashers, or `Slice`. -/
def isAppliedName (s : Name) : Bool :=
  -- A type of vectors is declared in the same way (#1813).
  isTupleName s || isOptionalName s || isLibraryName s || isVectorName s || s == sliceTyName ||
    s == staticName || s == codepointName || s == noneTypeName -- These are written with no arguments either.

/-- Whether `t` is a type whose name `isAppliedName` accepts. -/
def isAppliedTy : Ty → Bool
  | .struct s => isAppliedName s
  | _ => false

/-- The field of an optional value that holds what it has. -/
def heldField : Name := heldPrefix

/-- The place of what the optional value at `p` holds. -/
def heldPlace (p : Place) : Place := .index (.field p heldField) (.int 0)

/-- The place that a reference returned by a method of the value at `p`, of
the type `t`, points into: what it holds, for an optional value. -/
def referent (t : Ty) (p : Place) : Place :=
  if isOptionalTy t then heldPlace p else p

/-- Whether the place `p` lies in a hidden field of the variable `self`, a
part that the struct of a library type holds for its user. -/
def insideHidden : Place → Bool
  | .field (.var "self") f => f.startsWith "$"
  | .field p _ | .index p _ | .transferred p => insideHidden p
  | _ => false

/-- The type of the values that the field `f` of the type `t` holds for its
struct: the elements of the hidden list of an optional value, of a variant or
of a case of a `union` (`isHeldField`), the lanes of a vector, and `t` for any other
field. -/
def heldBy (f : Name) : Ty → Ty
  | .list t => if isHeldField f then t else .list t
  | .array t n => if f == lanesField then t else .array t n
  | t => t

/-- The type of the field `f` of the type `t` as its values are held: a field
that holds a value for its struct (`isHeldField`) does so itself, as an array of
one element does. -/
def heldInside (f : Name) : Ty → Ty
  | .list t => if isHeldField f then .array t 1 else .list t
  | t => t

/-- The callee of `a is b`, whose arguments are its operands, until their
types give the method that it calls. -/
def isCall : Name := "$is"

/-- The callee of `a is not b` (`isCall`). -/
def isNotCall : Name := "$isnot"

end MojoGrimoire.Core
