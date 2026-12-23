import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Slice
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
def isOptionalName (s : Name) : Bool := s.startsWith "Optional[" && s.endsWith "]"

/-- Whether `t` is a type of optional values. -/
def isOptionalTy : Ty → Bool
  | .struct s => isOptionalName s
  | _ => false

/-- Whether `s` names a type of the prelude applied to its arguments that
the program declares as a struct: one of tuples, of optional values or of
hashers, or `Slice`. -/
def isAppliedName (s : Name) : Bool :=
  -- A type of vectors is declared in the same way (#1813).
  isTupleName s || isOptionalName s || isLibraryName s || isVectorName s || s == sliceTyName

/-- Whether `t` is a type of tuples or of optional values. -/
def isAppliedTy (t : Ty) : Bool := isTupleTy t || isOptionalTy t

/-- The field of an optional value that holds what it has. -/
def heldField : Name := "$held"

/-- The place of what the optional value at `p` holds. -/
def heldPlace (p : Place) : Place := .index (.field p heldField) (.int 0)

/-- The place that a reference returned by a method of the value at `p`, of
the type `t`, points into: what it holds, for an optional value. -/
def referent (t : Ty) (p : Place) : Place := if isOptionalTy t then heldPlace p else p

/-- The type of the values that the field `f` of the type `t` holds for its
struct: the elements of the hidden list of an optional value, the lanes of a
vector, and `t` for any other field. -/
def heldBy (f : Name) : Ty → Ty
  | .list t => if f == heldField then t else .list t
  | .array t n => if f == lanesField then t else .array t n
  | t => t

/-- The callee of `a is b`, whose arguments are its operands, until their
types give the method that it calls. -/
def isCall : Name := "$is"

/-- The callee of `a is not b` (`isCall`). -/
def isNotCall : Name := "$isnot"

end MojoGrimoire.Core
