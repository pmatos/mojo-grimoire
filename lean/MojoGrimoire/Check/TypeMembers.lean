import MojoGrimoire.Check.MemberNames
import MojoGrimoire.Check.String
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.TypeValue

/-!
A member of a type of the library written where a type stands (#1596).

`List[Int].T` is the type that the parameter `T` has. Any other member is no type: a method or a
constant is a value, a method that the type declares several times has no one value, a field
needs a value of the type, and anything else is no attribute. The rule and its
probes are in `tests/sweep/type-places/README.md`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The type that stands for the text `members`, such as `.a.b`, after the type `t` with its
parameters. -/
def memberOfApplied (t : Ty) (members : String) : Ty := appliedTy members [t]

/-- What the member `m` of the type `t` of the library is, if it is known to have it. The name of
a generic type alone stands for the type. -/
def libraryKind? (t : Ty) (m : Name) : Option MemberKind :=
  match t with
  | .num _ | .struct "SIMD" | .struct "Scalar" => numberMembers.kind? m
  | .bool => boolMembers.kind? m
  | .string =>
    if overloadedStringMembers.contains m then some .overloaded
    else if stringHasMember m || m == "__len__" then some .method else none
  | .list _ | .struct "List" => listMembers.kind? m
  | .array .. | .struct "Array" => arrayMembers.kind? m
  | .struct "Optional" => optionalMembers.kind? m
  | .struct "Tuple" => tupleMembers.kind? m
  | .struct "DType" => dtypeMembers.kind? m
  | .struct "Error" => errorMembers.kind? m
  | .struct s =>
    if isOptionalName s then optionalMembers.kind? m else if isTupleName s then tupleMembers.kind? m else none
  | .fn _ r _ => match appliedGeneric? r with
    | some "Optional" => optionalMembers.kind? m
    | some "Tuple" => tupleMembers.kind? m
    | _ => none
  | _ => none

/-- The error of the member that the names `ks` give, `.a.b`, of the type `t` of the library, which
the text `x` names, where a type stands, or a type argument when `param` holds. -/
def libraryMemberError (param : Bool) (t : Ty) (x : String) (ks : List String) : CheckError :=
  let k := ks.headD ""
  match libraryKind? t k with
  | none => .unknownAttribute x k
  | some .field => .unknownVariable x
  | some .type => .arityMismatch x 1 0
  | some kind =>
    if let _ :: l :: _ := ks then .unknownAttribute x l
    else if param then .typeMismatch .unknown .unknown
    else if kind == .overloaded then .ambiguousCall k else .valueAsType (x ++ "." ++ k)

end MojoGrimoire.Check
