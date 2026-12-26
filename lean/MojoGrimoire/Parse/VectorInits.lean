import MojoGrimoire.Parse.Conversion
import MojoGrimoire.Parse.Counters

/-!
Values in braces where a number, a vector, an error or a type of the library is expected
(#1813, #1770).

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

/-- The value in the braces `f` around `n` arguments, which `elements` infers, where a
type of the library with arguments in brackets is expected, such as a deque, a counter or a
static tuple: what the call of the type `exp` with the same arguments makes. Arguments
that no initializer of it takes leave the braces with no type. -/
def TyEnv.bracedLibrary (prog : Program) (env : TyEnv) (f : Name) (exp : Ty) (n : Nat)
    (elements : List Ty → List (Expr × Option Ty)) : Option (Expr × Option Ty) := do
  let .struct s := exp | none
  -- `{fill=x}` for a static tuple is `{x}`.
  if (f == namedBraces || f == askedBraces) && (staticTuple? prog exp).isSome &&
      (((elements []).take (if f == askedBraces then n - 1 else n)).map fun r => (splitKeyword r.1).1) == [some "fill"] then
    return ← libraryCreation? prog env exp 1 fun ts => ((elements ts).take 1).map fun r => ((splitKeyword r.1).2, r.2)
  guard (f == setCall && isAppliedName s && (heldTy? prog exp).isNone && (variantTypes? prog exp).isNone &&
    (tupleTypes? prog exp).isNone && !isDictTy exp && !isSetTy exp)
  let misfit := (.call setCall ((elements []).map Prod.fst), none)
  match libraryCreation? prog env exp n elements with
  | some r => pure (match r.1 with
    | .call g _ => if g == noMatchName (methodCallee s "__init__") then misfit else r
    | _ => r)
  | none =>
    let ts := (← libraryInit prog exp).map (·.ty)
    pure (if ts.length == n && env.fitAll prog ts elements then (construction exp ((elements ts).map Prod.fst), some exp)
      else misfit)

/-- The value in the braces `f` around `n` arguments, which `elements` infers, where
the type `exp` is expected: a number, a vector or an error (`TyEnv.bracedNumber`), a value of
the library (`TyEnv.bracedLibrary`), or what `bracesValue` gives. -/
def TyEnv.braced (prog : Program) (env : TyEnv) (f : Name) (exp : Ty) (n : Nat)
    (elements : List Ty → List (Expr × Option Ty)) : Option (Expr × Option Ty) :=
  env.bracedNumber prog f exp (.mk fun _ => elements []) <|> env.bracedLibrary prog f exp n elements <|>
    bracesValue prog env f exp n elements

end MojoGrimoire.Parse
