import MojoGrimoire.Core.DType
import MojoGrimoire.Parse.CaseTypes
import MojoGrimoire.Check.OperatorNames
import MojoGrimoire.Check.Signature

/-!
How a program names a case of an `enum` or a `union` (#1810).

`E.a` and `E.a(x)` make a value by the static method of the case. An `enum`
has no parentheses, so there the name alone is the call, and it can be
reached through a value of the type too. `.a` and `.a(x)` take the type from
the one that is expected where they stand (`MojoGrimoire.Parse.ExpectedMembers`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The cases of the type `t`, if it has any. -/
def casesOf? (prog : Program) : Ty → Option CaseType
  | .struct s => prog.cases.find? (·.name == s)
  | _ => none

/-- The value that the case `c` of the type `t` names, if `t` is an `enum`
with such a case. -/
def caseOfEnum (prog : Program) (t : Ty) (c : Name) : Option (Expr × Option Ty) := do
  let k ← casesOf? prog t
  guard (!k.union && k.cases.any (·.1 == c))
  pure (.call (methodCallee k.name c) [], some t)

/-- The value of the library's `DType` that its member `c` is, if `t` is that
type (`MojoGrimoire.Comptime.runningDType`). -/
def memberOfDType (prog : Program) (t : Ty) (c : Name) : Option (Expr × Option Ty) := do
  guard (t == .struct "DType" && (findStruct prog "DType").any isLibraryDType)
  pure (.call "DType" [.call madeMark [], .num (dtypeCodeValue (← NumTy.ofDType? c))], some t)

mutual
/-- Whether the expression `e` starts with `.c` or `.c(…)` (`caseOfExpected`), as
`.c.m().n` does. The type that is expected of all of `e` is then the one that has
the member `c`. It still does when it was inferred with no type expected. -/
def startsExpected : Expr → Bool
  | .call f _ => f == caseOfExpected true || f == caseOfExpected false || f == CaseFault.untyped.callee
  | .place p | .transfer p | .copy p | .method p _ _ => placeStartsExpected p
  | _ => false

/-- Whether the place `p` starts with `.c` or `.c(…)`. -/
def placeStartsExpected : Place → Bool
  | .deref _ e => startsExpected e
  | .field p _ | .index p _ | .transferred p => placeStartsExpected p
  | .var _ => false
end

mutual
/-- The expression `e`, which starts with `.c` or `.c(…)`, with `T.c` for it, where
`T` is a name of the type that is expected. -/
def startedBy (T : Name) : Expr → Expr
  | .call f (.str c :: args) =>
    if f == caseOfExpected true then .method (.var T) c args else
    if f == caseOfExpected false then .place (.field (.var T) c) else .call f (.str c :: args)
  | .place p => .place (placeStartedBy T p)
  | .transfer p => .transfer (placeStartedBy T p)
  | .copy p => .copy (placeStartedBy T p)
  | .method p m args => .method (placeStartedBy T p) m args
  | e => e

/-- The place `p`, which starts with `.c` or `.c(…)`, with `T.c` for it. -/
def placeStartedBy (T : Name) : Place → Place
  | .deref x e => match startedBy T e with
    | .place p => p
    | e => .deref x e
  | .field p c => .field (placeStartedBy T p) c
  | .index p i => .index (placeStartedBy T p) i
  | .transferred p => .transferred (placeStartedBy T p)
  | .var x => .var x
end

/-- The type that the operand `e` of `op` is expected to have, when it starts with `.c`,
beside another of the type `t`: that of the other parameter of the method that the
operator calls on it, which on the right operand is the `reflected` one. A number and
the library's types have it for their own type, but no string is added on the right
of `.c`. Nothing is expected beside `and` and
`or`, nor where the struct lacks the method or has several of the name. -/
def besideTy (prog : Program) (op : BinOp) (reflected : Bool) (e : Expr) (t : Unit → Option Ty) : Ty :=
  if op == .and || op == .or || !startsExpected e then .unknown else
  let m := if reflected then reflectedMethod op else binaryMethod op
  match t () with
  | none => .unknown
  | some (.str _) | some .string => if reflected && !compares op then .unknown else .string
  | some (.struct s) => match findStruct prog s with
    | none => .struct s
    | some sd => match sd.methods.filter fun fd => fd.name == m || fd.name.startsWith (m ++ "$") with
      | [fd] => (fd.params[1]?).elim .unknown (·.ty)
      | [] => if compares op then .struct s else .unknown
      | _ => .unknown
  | some t => t

/-- The callee of the question which type is expected of the member `.c` with
the number that is its argument: a list of that type is the other. The pass for
compile-time code asks it (`MojoGrimoire.Comptime.withMembers`). -/
def memberQuestion : Name := "$membertype"

/-- What the declaration of `a` that stands where a value does means, `var a` or
`ref a` with the callee `f`: no type is known for the name. -/
def declaredValue? (f : Name) (args : List Expr) : Option (Expr × Option Ty) :=
  if f != "$var" && f != "$ref" then none else
  some (.call (CaseFault.type (match args with | [.place (.var x)] => x | _ => "_")).callee [], none)

end MojoGrimoire.Parse
