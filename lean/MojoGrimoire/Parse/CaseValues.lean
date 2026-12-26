import MojoGrimoire.Core.DType
import MojoGrimoire.Parse.CaseTypes
import MojoGrimoire.Check.OperatorNames
import MojoGrimoire.Check.Signature

/-!
How a program names a case of an `enum` or a `union` (#1810).

`E.a` and `E.a(x)` make a value by the static method of the case. An `enum`
has no parentheses, so there the name alone is the call, and it can be
reached through a value of the type too. `.a` and `.a(x)` take the type from
the one that is expected where they stand (`MojoGrimoire.Parse.ExpectedMembers`);
`MojoGrimoire.Parse.besideMember` tells which one that is beside an operator.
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

/-- The call `p.m(args)` where `m` is a case of the `enum` that `p` names or that
the value at `p`, of the type `pt`, has: a call of that case, which is a value.
`infer` gives the arguments where the parameters it takes are expected. -/
def calledCase (prog : Program) (p : Place) (pt : Option Ty) (m : Name) (infer : List Param → List Expr) :
    Option (Expr × Option Ty) := do
  let t ← pt <|> (match p with | .var x => some (.struct x) | _ => none)
  let (e, _) ← caseOfEnum prog t m
  match (findStruct prog (typeName t)).bind (findMethod · "__call__") with
  | some fd => pure (.method (.deref "$refCase" e) "__call__" (infer (fd.params.drop 1)), some fd.result)
  | none => pure (.callValue t e (infer []), none)

/-- The value of the library's `DType` that its member `c` is, if `t` is that
type (`MojoGrimoire.Comptime.runningDType`). -/
def memberOfDType (prog : Program) (t : Ty) (c : Name) : Option (Expr × Option Ty) := do
  guard (t == .struct "DType" && (findStruct prog "DType").any isLibraryDType)
  pure (.call "DType" [.call madeMark [], .num (dtypeCodeValue (← NumTy.ofDType? c))], some t)

/-- The callee of the question which type is expected where an expression that starts
with `.c` stands (`MojoGrimoire.Comptime.withMembers`). It stands for the start of it. -/
def askedOfStart : Name := "$askedstart"

mutual
/-- Whether the expression `e` starts with `.c` or `.c(…)` (`caseOfExpected`), as
`.c.m().n` does. The type that is expected of all of `e` is then the one that has
the member `c`. It still does when it was inferred with no type expected. -/
def startsExpected : Expr → Bool
  | .call f _ => [caseOfExpected true, caseOfExpected false, askedOfStart, CaseFault.untyped.callee].contains f
  | .place p | .transfer p | .copy p | .method p _ _ => placeStartsExpected p
  | .callValue _ c _ => startsExpected c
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
  | .callValue t c args => .callValue t (startedBy T c) args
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

/-- The callee of the question which type is expected of the member `.c` with
the number that is its argument: a list of that type is the other. The pass for
compile-time code asks it (`MojoGrimoire.Comptime.withMembers`). -/
def memberQuestion : Name := "$membertype"

/-- Whether the expression is a member written with no type, `.c`, or braces with names,
`{x=e}` (#1810). -/
def isUntypedMember : Expr → Bool
  | .call f _ => [caseOfExpected true, caseOfExpected false, askedOfStart, "$braces", "$askedbraces"].contains f
  | _ => false

/-- Whether the expression takes its type from where it stands: one that starts with `.c`
(`startsExpected`), or braces with names. -/
def lacksType (e : Expr) : Bool := startsExpected e || isUntypedMember e

/-- Whether `e` is a literal in braces: a set, a dictionary, or the arguments of
an initializer. -/
def inBraces (e : Expr) : Bool := e matches .call "$setOf" _ | .call "$dict" _

/-- Whether the expression takes the type expected of it where one is known: one that has no
type of its own (`lacksType`), or a literal in braces, which has one only where none is expected
(#1770). -/
def takesExpected (e : Expr) : Bool := lacksType e || inBraces e

/-- The type that a literal in braces `e` on one side of an operator is expected to
have, beside another of the type `t`: `t`, when that is a dictionary, a set or a tuple (#1770), or a vector and `e` holds values (#1813). -/
def besideBraces (t : Option Ty) (e : Expr) : Ty :=
  if inBraces e && t.any (fun t => isDictTy t || isSetTy t || e matches .call "$setOf" _ && (isTupleTy t || t.lanes?.isSome)) then t.getD .unknown
  else .unknown

/-- What the declaration of `a` that stands where a value does means, `var a` or
`ref a` with the callee `f`: no type is known for the name. -/
def declaredValue? (f : Name) (args : List Expr) : Option (Expr × Option Ty) :=
  if f != "$var" && f != "$ref" then none else
  some (.call (CaseFault.type (match args with | [.place (.var x)] => x | _ => "_")).callee [], none)

end MojoGrimoire.Parse
