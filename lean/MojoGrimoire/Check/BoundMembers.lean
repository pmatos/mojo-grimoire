import MojoGrimoire.Check.Env
import MojoGrimoire.Check.RangeMethods

/-!
The type of a member of a value named without a call, and the error when it is
no part of the value (`MojoGrimoire.Check.memberKind?`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The number of methods that the struct type `t` declares under the name `f`, or two for a method
that a `StaticString` has several of. -/
def methodsNamed (prog : Program) (t : Ty) (f : Name) : Nat :=
  if t == staticText && overloadedSpanMembers.contains f then 2 else
  match t with
  | .struct s => (findStruct prog s).elim 0 (·.methods.countP (baseName ·.name == f))
  | _ => 0

/-- The error of the method `f` of a value of type `t` named without a call, if
it is one: `unsupportedBoundMethod`, or `ambiguousCall` when it is overloaded
(#935, #238, #1819), as `__init__` always is, but the length of a text needs a unit. -/
def boundMethod? (prog : Program) (t : Ty) (f : Name) : Option CheckError :=
  if isTextSpan t || t == staticText then
    if spanHasMember f && !spanValueMembers.contains f then some (boundSpanMember f) else none
  else
  match memberKind? prog t f with
  | some k => k.unbound? t f
  | none =>
    if let .str _ := t then boundTextMember true f
    else if isView t && (methodSig prog t f 0).isOk || boundRangeMethod f && (rangeType? t).isSome then
      some (.unsupportedBoundMethod f)
    else match methodsNamed prog t f with
      | 0 => if f == "__init__" && (match t with | .struct s => (findStruct prog s).isSome | _ => false) then some (.ambiguousCall f) else none
      | 1 => some (.unsupportedBoundMethod f)
      | _ => some (.ambiguousCall f)

/-- Whether no assignment can change the member `f` of a value of type `t`: it is
a method, or what the type alone gives (#1036). -/
def fixedMember (prog : Program) (t : Ty) (f : Name) : Bool :=
  (boundMethod? prog t f).isSome || memberKind? prog t f matches some .constant | some .type

/-- The type of the field `f` of a value of type `t`. A list has the field
`_len`. A method has none (`boundMethod?`). Of what the type alone gives, only
an assignment to a part reaches the checker, which is `immutablePlace`. -/
def memberTy (prog : Program) (f : Name) (t : Ty) : Except CheckError Ty :=
  if let some err := boundMethod? prog t f then .error err
  else if memberKind? prog t f matches some .constant | some .type then .error (.immutablePlace (.var f))
  else fieldOf prog t f

end MojoGrimoire.Check
