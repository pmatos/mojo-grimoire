import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Parse.Dispatch

/-!
Generic functions as values (#1597).

A generic function is a value once its type arguments are written, `ident[Int]`,
as it is a callee then: the value is the instance that the call
`ident[Int](…)` runs, of the type of that instance.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The text of the type argument that the parser read as the index `e`: that of
a type written in full, such as `List[Int]`, is the text of the type. -/
def writtenArgument : Expr → String
  | .call "$type" [.list t []] => Print.tyText t
  | e => typeArgText e

/-- The generic function `g` with the type arguments `args` written, as a value:
its instance (`bindTypeArgs`), of the type that this has once the program declares
it. None when no function `g` with type parameters is in scope. -/
def genericValue? (prog : Program) (env : TyEnv) (g : Name) (args : List String) : Option (Expr × Option Ty) := do
  guard (env.lookup g).isNone
  let tps ← prog.generics.lookup g
  let f := instanceName g (bindTypeArgs (tps.map (·.1)) args)
  return (.funRef f, (findFun prog f).map (funTy prog))

/-- What the name `x`, `g[A, B]`, stands for as a value when `g` is a generic
function (`genericValue?`). -/
def instanceValue? (prog : Program) (env : TyEnv) (x : Name) : Option (Expr × Option Ty) := do
  let (g, args) ← decodeInstance x
  genericValue? prog env g (args.filter (· != ""))

/-- The place `p` where a member of it is used: an instance of a generic function,
which has no members, stands there by its name. -/
def instanceBase (prog : Program) (env : TyEnv) (p : Place) : Place :=
  match p with
  | .index (.var g) i =>
    match genericValue? prog env g (((indices? i).getD [i]).map writtenArgument) with
    | some (.funRef f, _) => .var f
    | _ => p
  | _ => p

/-- The place `p` where brackets follow it: a method of a struct, whose parameters
they would give, stands there by its name as a callee. -/
def methodBase (prog : Program) (env : TyEnv) (p : Place) : Place :=
  match p with
  | .field (.var x) m =>
    let s := match env.lookup x with
      | some (.struct s) => s
      | some _ => ""
      | none => x
    if (findStruct prog s).any fun sd => sd.methods.any (baseName ·.name == m) then .var (methodCallee s m) else p
  | _ => p

end MojoGrimoire.Parse
