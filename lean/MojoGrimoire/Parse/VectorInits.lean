import MojoGrimoire.Parse.Conversion
import MojoGrimoire.Parse.DictValues

/-!
Values in braces where a number or a vector is expected (#1813).

`{1, 2}` where the type `T` is expected is `T(1, 2)`, so `{}` is a zero, or a
vector of them, and `{x}` converts `x` as `T(x)` does
(`tests/sweep/vector-inits/README.md`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The value in the braces `f` around the inferred `args`, where the type
`exp`, that of a number, a `Bool`, a `String` or a vector, is expected. Several
values for one number are left to the call of its type, which the model does
not have. -/
def TyEnv.bracedNumber (prog : Program) (env : TyEnv) (f : Name) (exp : Ty)
    (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  guard (f == setCall && (exp.isNum || exp matches .bool | .string || exp.lanes?.isSome))
  let t := typeName exp
  pure ((env.conversion prog t args).getD (.call t (args.get.map (·.1)), some exp))

end MojoGrimoire.Parse
