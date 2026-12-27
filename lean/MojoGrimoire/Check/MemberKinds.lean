import MojoGrimoire.Check.CollectionMembers
import MojoGrimoire.Check.MemberNames
import MojoGrimoire.Check.ParametricMethods
import MojoGrimoire.Check.String
import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Core.DType
import MojoGrimoire.Core.TextView

/-!
What a member of a type is, and what a use of it that is no call means (#935,
#1036). A program may name a member on a value, `x.m`, or on the type, `T.m`.

* A method named on a value without a call is no value: `unsupportedBoundMethod`,
  `ambiguousCall` when the type declares it several times, and
  `violatedConstraint` when only other parameters of the type have it.
* No assignment changes a method or what the type alone gives, a constant or a
  type: `immutablePlace`. A part of a value is a place like any other, but the
  name of the type has none, `unknownVariable`.
* On the name of a type that has parameters, `Optional.T`, what the type alone
  gives lacks these: `arityMismatch`.

The rule and its probes are in `tests/sweep/prelude-members/README.md`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the number type `t` lacks the method `m`, which others have: a
float is no power of two and has no place for padding, and only an `Int`
counts its digits. -/
def numberLacks (t : NumTy) (m : Name) : Bool :=
  if m == "_decimal_digit_count" then t != .int .int else t matches .float _

/-- What the member `m` of a String is, if it has one. -/
def stringKind? (m : Name) : Option MemberKind :=
  if !stringHasMember m then none
  else if stringValueMembers.contains m then some .constant
  else if overloadedStringMembers.contains m then some .overloaded
  else some .method

/-- The members of the library's type of the name `s`, unless the program
declares a type of that name. -/
def namedMembers? (prog : Program) (s : Name) : Option Members :=
  if isTupleName s then some tupleMembers
  else if isOptionalName s then some optionalMembers
  else if s == codepointName then some codepointMembers
  else if isAppliedName s then (genericOf? s).bind collectionMembers?
  else if (findStruct prog s).any (!isLibraryDType ·) then none
  else match s with
    | "DType" => some dtypeMembers
    | "Error" | "Error$builtin" => some errorMembers
    | "Codepoint" => some codepointMembers
    | "StopIteration" => some stopIterationMembers
    | "Slice" => some sliceMembers
    | "FileHandle" => some fileMembers
    | "SIMD" | "Scalar" => some numberMembers
    | "Optional" => some optionalMembers
    | "Array" => some arrayMembers
    | "List" => some listMembers
    | _ => none

/-- What the member `m` of the type `t` of the library is, if the type has it. -/
def memberKind? (prog : Program) (t : Ty) (m : Name) : Option MemberKind :=
  match t with
  | .num n => (numberMembers.kind? m).map fun k =>
    if k == .constrained && !numberLacks n m then .method else k
  | .bool => boolMembers.kind? m
  | .string => stringKind? m
  | .list _ => listMembers.kind? m
  | .array .. => arrayMembers.kind? m
  | .listIter u (.view _) | .listIter u (.held ..) =>
    if u == .struct "$text" then none else viewMembers.kind? m
  | .struct s => (namedMembers? prog s).bind (·.kind? m)
  | _ => none

/-- The members that say whether copying, moving or destroying a value only
copies its bytes, or does nothing. Every type has them, but the first only one
whose values can be copied. -/
def triviallyFlags : List Name :=
  ["__unsafe_is_trivially_copyable", "__unsafe_is_trivially_movable", "__unsafe_is_trivially_deinitable"]

/-- Whether a member of the kind `k` is a method. -/
def MemberKind.isMethod (k : MemberKind) : Bool :=
  k matches .method | .overloaded | .constrained

/-- The error of the method `m`, of the kind `k`, of a value of the type `t`
named without a call, if it is a method. -/
def MemberKind.unbound? (k : MemberKind) (t : Ty) (m : Name) : Option CheckError :=
  match k with
  | .method => some (if m == "__len__" && t == .string then .ambiguousStringLength else .unsupportedBoundMethod m)
  | .overloaded => some (.ambiguousCall m)
  | .constrained => some (.violatedConstraint t m)
  | _ => none

/-- The generic types of the prelude whose members are known here, without their
parameters. -/
def openTypes : List Name := ["Array", "List", "Optional", "SIMD", "Scalar"]

/-- The generic type that the name `x` of a type names, `List` in `List[Int]`. -/
def genericHead (x : Name) : Name := (x.takeWhile (· != '[')).toString

/-- Whether the member of the kind `k` of the type that `x` names lacks the
parameters of that type: of a list, the constants need none. -/
def lacksParameters (x : Name) (k : MemberKind) : Bool :=
  openTypes.contains x && !k.isMethod && !(x == "List" && k == .constant)

/-- What the member `m` of the generic type of the library is that `x` names with its arguments, as
in `Dict[Int, String]`. -/
def appliedKind? (x m : Name) : Option MemberKind := do
  guard (x.contains '[')
  let g := genericHead x
  (← if g == "Tuple" then some tupleMembers else collectionMembers? g).kind? m

/-- The error of keeping a value of the type `t`, where `t` is that of a method named on
a generic type without its parameters, `Optional.copy`, which the method lacks too, or of a method with
parameters of its own (`parametricMethods`). A part that such a name stands for has no copy. -/
def openMember? (t : Ty) : Option CheckError := do
  let parts := (← heldMethod? t).splitOn "."
  let m ← parts.getLast?
  let x := ".".intercalate parts.dropLast
  if appliedKind? x m == some .field then return .implicitCopy (.struct (x ++ "." ++ m))
  guard (openTypes.contains x || x.contains '[' && (parametricMethods (genericHead x)).contains m)
  some (.arityMismatch x 1 0)

/-- What the member `m` of the type that the name `x` of the prelude names is, if
the type has it. -/
def typeKind? (prog : Program) (x m : Name) : Option MemberKind :=
  if preludeTypes.contains x || openTypes.contains x then memberKind? prog (namedTy x) m
  else if openTypes.contains (genericHead x) then memberKind? prog (.struct (genericHead x)) m else appliedKind? x m

/-- The error of the member `m` of the name `x` of a type or a trait of the prelude,
where an assignment names it: every other use of a member that there is, is
outside the subset or has a value (`MojoGrimoire.Parse.TyEnv.typeMember`). A trait
has no members. -/
def typeMemberError? (prog : Program) (x m : Name) : Option CheckError :=
  match typeKind? prog x m with
  | some .field => some (.unknownVariable x)
  | some k => some (if lacksParameters x k then .arityMismatch x 1 0
      else .immutablePlace (.field (.var x) m))
  | none => if isOriginName x || (preludeTypes ++ openTypes ++ preludeTraits).contains x || openTypes.contains (genericHead x) then some (.unknownAttribute x m) else none

/-- The error of the call `x.m()` of a member named on a type of the prelude: a
method has no value to work on, and what the type alone gives is no function. -/
def typeCallError? (prog : Program) (x m : Name) : Option CheckError :=
  match typeMemberError? prog x m, typeKind? prog x m with
  | some (.immutablePlace _), some .overloaded => some (.noMatchingInit .unknown)
  | some (.immutablePlace _), some k => some (if k.isMethod then .arityMismatch m 1 0 else .missingMethod (.struct x) "__call__")
  | e, _ => e

end MojoGrimoire.Check
