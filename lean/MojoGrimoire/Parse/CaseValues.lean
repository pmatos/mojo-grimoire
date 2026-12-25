import MojoGrimoire.Core.DType
import MojoGrimoire.Parse.CaseTypes
import MojoGrimoire.Check.Signature

/-!
How a program names a case of an `enum` or a `union` (#1810).

`E.a` and `E.a(x)` make a value by the static method of the case. An `enum`
has no parentheses, so there the name alone is the call, and it can be
reached through a value of the type too. `.a` and `.a(x)` take the type from
the one that is expected where they stand; `MojoGrimoire.Parse.besideMember`
tells which one that is beside an operator.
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

/-- The callee of the question which type is expected of the member `.c` with
the number that is its argument: a list of that type is the other. The pass for
compile-time code asks it (`MojoGrimoire.Comptime.withMembers`). -/
def memberQuestion : Name := "$membertype"

/-- The call `f(args)` that stands for `.c` or `.c(…)`, if it does
(`caseOfExpected`), where the type `exp` is expected: a call of a static
method of that type. `infer` gives the arguments, the name of the case
first, where the parameters it takes are expected of them. -/
def expectedCase (prog : Program) (exp : Ty) (f : Name) (args : List Expr)
    (infer : List Param → List Expr) : Option (Expr × Option Ty) :=
  if f != caseOfExpected true && f != caseOfExpected false then none else
  let asked : Option (Expr × Option Ty) := do
    let [.str c, .int i] := args | none
    guard (f == caseOfExpected false && exp != .unknown)
    (caseOfEnum prog exp c).or (memberOfDType prog exp c) <|>
      some (.call memberQuestion [.int i, .list exp []], some exp)
  asked.or <| some <| match exp, args with
    | .struct s, .str c :: _ =>
      let made := if f == caseOfExpected false then (caseOfEnum prog exp c).or (memberOfDType prog exp c) else
        calledCase prog (.var s) (some exp) c (fun ps => (infer (⟨.read, "case", .string⟩ :: ps)).tail) <|> do
        let sd ← findStruct prog s
        guard (sd.statics.contains c)
        let fd ← findMethod sd c
        let args := infer (⟨.read, "case", .string⟩ :: (funSig fd false).params)
        pure (.call (methodCallee s c) args.tail, some fd.result)
      made.getD (if s == "DType" then .call (CaseFault.member s c).callee [] else .place (.field (.var s) c), none)
    | _, _ => (.call CaseFault.untyped.callee [], none)

/-- Whether the expression is a member written with no type, `.c`, or braces with names,
`{x=e}` (#1810). -/
def isUntypedMember : Expr → Bool
  | .call f _ => [caseOfExpected true, caseOfExpected false, "$braces", "$askedbraces"].contains f
  | _ => false

/-- Whether `e` is a literal in braces: a set, a dictionary, or the arguments of
an initializer. -/
def inBraces (e : Expr) : Bool := e matches .call "$setOf" _ | .call "$dict" _

/-- The type that a literal in braces `e` on one side of an operator is expected to
have, beside another of the type `t`: `t`, when that is a dictionary or a set (#1770), or a vector and `e` holds values (#1813). -/
def besideBraces (t : Option Ty) (e : Expr) : Ty :=
  if inBraces e && t.any (fun t => isDictTy t || isSetTy t || e matches .call "$setOf" _ && t.lanes?.isSome) then t.getD .unknown
  else .unknown

/-- What the declaration of `a` that stands where a value does means, `var a` or
`ref a` with the callee `f`: no type is known for the name. -/
def declaredValue? (f : Name) (args : List Expr) : Option (Expr × Option Ty) :=
  if f != "$var" && f != "$ref" then none else
  some (.call (CaseFault.type (match args with | [.place (.var x)] => x | _ => "_")).callee [], none)

end MojoGrimoire.Parse
