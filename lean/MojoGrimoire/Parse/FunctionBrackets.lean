import MojoGrimoire.Parse.InferExpr

/-!
The calls of the functions of the prelude with a type in brackets, such as
`max[Int](a, b)` (#1824).

Most of these functions have several declarations, and a call that fits none of
them says no more than that. One with a single declaration has the error of what
does not fit it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The parameter of the function `f` of the prelude that is the type of its arguments,
by its name, if it has one. -/
def typeParameter? (f : Name) : Option Name :=
  match f with
  | "any" | "all" => some "IterableType"
  | "min" | "max" | "abs" | "divmod" | "swap" | "repr" | "len" => some "T"
  | _ => none

/-- The functions of the prelude with one declaration. -/
def singleFunctions : List Name := ["abs", "divmod", "swap", "chr"]

/-- The call of the function `f` with brackets that do not fit it, for the reason `why`. -/
def misfitBrackets (f : Name) (why : Misbinding) (args : List Expr) : Expr :=
  .call (if singleFunctions.contains f then misboundCallee why else noMatchName f) args

/-- The call of the function `f`, one with `typeParameter?`, whose type is `a` as the
brackets write it. A name that nothing declares is the error itself. The arguments of a
function with several declarations have to fit the type. -/
def typedCall (prog : Program) (env : TyEnv) (f : Name) (a : Expr) (args : List Expr) : Expr :=
  let same := .callValue .unknown (.place (.index (.var f) a)) args
  let unfit := .call (noMatchName f) args
  match bracketType prog a with
  | .error _ => match a with
    | .place (.var x) => if (env.lookup x).isNone && (findFun prog x).isNone then a else same
    | _ => same
  | .ok t =>
    if singleFunctions.contains f then same else
    if (f == "any" || f == "all") && t.vector?.isSome then unfit else
    match args.mapM fun e => argumentFor prog env t (e, (inferExpr prog env .unknown e).2) with
    | none => unfit
    | some es => if f == "len" then .call f es else same

/-- The call of the function `f` of the prelude with the brackets `written` on the arguments
`args`, whose own calls are bound. -/
def bindBrackets (prog : Program) (env : TyEnv) (f : Name) (written : List BracketArg) (args : List Expr) : Expr :=
  match written, typeParameter? f with
  | [(none, a)], some _ => typedCall prog env f a args
  | [(some x, a)], some y => if x == y then typedCall prog env f a args else misfitBrackets f (.unexpected x) args
  | _, _ => misfitBrackets f .extra args

/-- Whether the calls of `f` with brackets are for `bindBrackets`: it is one of these
functions of the prelude, and nothing else has its name. -/
def hasBrackets (prog : Program) (env : TyEnv) (f : Name) : Bool :=
  ((typeParameter? f).isSome || singleFunctions.contains f || ["round", "pow", "hex", "bin", "oct", "ord"].contains f) &&
    builtinName prog f && (env.lookup f).isNone

end MojoGrimoire.Parse
