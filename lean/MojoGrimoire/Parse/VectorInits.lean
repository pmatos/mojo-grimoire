import MojoGrimoire.Parse.Conversion
import MojoGrimoire.Parse.DictValues

/-!
Values in braces where a number, a vector or an error is expected (#1813, #1770).

`{1, 2}` where the type `T` is expected is `T(1, 2)`, so `{}` is a zero, or a
vector of them, and `{x}` converts `x` as `T(x)` does
(`tests/sweep/vector-inits/README.md`). An `Error` is made of its text in the same way, so
`{1, 2}` is the error `12`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The value in the braces `f` around the inferred `args`, where the type
`exp`, that of a number, a `Bool`, a `String`, an `Error` or a vector, is expected. Several
values for one number are left to the call of its type, which the model does
not have. -/
def TyEnv.bracedNumber (prog : Program) (env : TyEnv) (f : Name) (exp : Ty)
    (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  guard ((f == setCall || f == openBracesCall) && (exp.isNum || exp matches .bool | .string || exp.lanes?.isSome ||
    exp == errorTy prog && builtinName prog "Error"))
  let t := typeName exp
  pure ((env.conversion prog t args).getD (.call t (args.get.map (·.1)), some exp))

/-- The value in the braces `f` around `n` arguments, which `elements` infers, where
the type `exp` is expected: a number, a vector or an error (`TyEnv.bracedNumber`), or what
`bracesValue` gives. -/
def TyEnv.braced (prog : Program) (env : TyEnv) (f : Name) (exp : Ty) (n : Nat)
    (elements : List Ty → List (Expr × Option Ty)) : Option (Expr × Option Ty) :=
  env.bracedNumber prog f exp (.mk fun _ => elements []) <|> bracesValue prog env f exp n elements

end MojoGrimoire.Parse
