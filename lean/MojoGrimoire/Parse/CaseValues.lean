import MojoGrimoire.Core.DType
import MojoGrimoire.Parse.CaseTypes
import MojoGrimoire.Check.Signature

/-!
How a program names a case of an `enum` or a `union` (#1810).

`E.a` and `E.a(x)` make a value by the static method of the case. An `enum`
has no parentheses, so there the name alone is the call, and it can be
reached through a value of the type too. `.a` and `.a(x)` take the type from
the one that is expected where they stand, which for the right side of an
operator is the type of the left one.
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
      let made := if f == caseOfExpected false then (caseOfEnum prog exp c).or (memberOfDType prog exp c) else do
        let sd ← findStruct prog s
        guard (sd.statics.contains c)
        let fd ← findMethod sd c
        let args := infer (⟨.read, "case", .string⟩ :: (funSig fd false).params)
        pure (.call (methodCallee s c) args.tail, some fd.result)
      made.getD (if s == "DType" then .call (CaseFault.member s c).callee [] else .place (.field (.var s) c), none)
    | _, _ => (.call CaseFault.untyped.callee [], none)

/-- Whether the expression is a member written with no type, `.c` (#1810). -/
def isUntypedMember : Expr → Bool
  | .call f _ => f == caseOfExpected true || f == caseOfExpected false
  | _ => false

/-- Whether `e` is a literal in braces: a set, a dictionary, or the arguments of
an initializer. -/
def inBraces (e : Expr) : Bool := e matches .call "$setOf" _ | .call "$dict" _

/-- The type that one side `e` of an operator is expected to have, beside
another of the type `t`: `t` for a case of no written type, and for a literal in
braces beside a dictionary or a set (#1770). -/
def besideCase (t : Option Ty) (e : Expr) : Ty :=
  let braces := inBraces e && t.any fun t => isDictTy t || isSetTy t
  if isUntypedMember e || braces then t.getD .unknown else .unknown

/-- The right side `e` of an operator, which `infer` gives where a type is
expected, beside a left one of the type `t`. A literal in braces that does not
fit `t` has its own type, which the operator does not take. -/
def besideValue (t : Option Ty) (e : Expr) (infer : Ty → Expr × Option Ty) : Expr × Option Ty :=
  let r := infer (besideCase t e)
  if inBraces e && r.2.isNone then infer .unknown else r

/-- The type that the left side `a` of the operator `op` is expected to have, before
another of the type `t` (`besideCase`). In braces it has one only in a
comparison, which the right side may answer. -/
def beforeCase (op : BinOp) (t : Option Ty) (a : Expr) : Ty :=
  if [.eq, .ne, .lt, .le, .gt, .ge].contains op || isUntypedMember a then besideCase t a else .unknown

/-- What the declaration of `a` that stands where a value does means, `var a` or
`ref a` with the callee `f`: no type is known for the name. -/
def declaredValue? (f : Name) (args : List Expr) : Option (Expr × Option Ty) :=
  if f != "$var" && f != "$ref" then none else
  some (.call (CaseFault.type (match args with | [.place (.var x)] => x | _ => "_")).callee [], none)

end MojoGrimoire.Parse
