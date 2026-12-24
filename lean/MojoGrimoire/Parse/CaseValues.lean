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

/-- The call `f(args)` that stands for `.c` or `.c(…)`, if it does
(`caseOfExpected`), where the type `exp` is expected: a call of a static
method of that type. `infer` gives the arguments, the name of the case
first, where the parameters it takes are expected of them. -/
def expectedCase (prog : Program) (exp : Ty) (f : Name) (args : List Expr)
    (infer : List Param → List Expr) : Option (Expr × Option Ty) :=
  if f != caseOfExpected true && f != caseOfExpected false then none else
  some <| match exp, args with
    | .struct s, .str c :: _ =>
      -- A type of a number stays as it is written: the model has no values of `DType` (#1813).
      if f == caseOfExpected false && s == "DType" && (findStruct prog s).isNone then (.call f args, none) else
      let made := if f == caseOfExpected false then caseOfEnum prog exp c else do
        let sd ← findStruct prog s
        guard (sd.statics.contains c)
        let fd ← findMethod sd c
        let args := infer (⟨.read, "case", .string⟩ :: (funSig fd false).params)
        pure (.call (methodCallee s c) args.tail, some fd.result)
      made.getD (.place (.field (.var s) c), none)
    | _, _ => (.call CaseFault.untyped.callee [], none)

/-- The type that one side `e` of an operator is expected to have, beside
another of the type `t`: `t` for a case of no written type. -/
def besideCase (t : Option Ty) : Expr → Ty
  | .call f _ => if f == caseOfExpected true || f == caseOfExpected false then t.getD .unknown else .unknown
  | _ => .unknown

end MojoGrimoire.Parse
