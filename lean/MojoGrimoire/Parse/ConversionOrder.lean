import MojoGrimoire.Parse.InferExpr

/-!
When the conversions of a call's arguments run (#1753).

A call evaluates every argument before it converts any, and then runs the
conversions that `@implicit` initializers make in the order of its
parameters. So in `f(e(1), e(2))`, where both arguments are converted, both
calls of `e` run first. An element of a list or a tuple literal is converted
as soon as it is evaluated instead.

A constant of compile-time code and a default value (`madeConstant`) are made
after all of these, in the order of the parameters (#1689).

In `q[i] = v`, which calls the setter of a struct, the value `v` first takes
the type that the getter gives. Only then are the index and the value
converted, as the arguments of the setter.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the program declares a conversion. -/
def hasConversions (prog : Program) : Bool := prog.structs.any (!·.implicitInits.isEmpty)

/-- Whether inference made the argument `arg` from `raw` by converting it
(`converted?`). -/
def TyEnv.convertsArg (prog : Program) (env : TyEnv) (raw arg : Expr) : Bool :=
  match arg with
  | .call n (_ :: _) => (findStruct prog n).any fun sd => !sd.implicitInits.isEmpty &&
      (inferExpr prog env .unknown raw).2 != some (.struct sd.name)
  | _ => false

/-- Whether the place `p` runs nothing when it is located. -/
def TyEnv.settled (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ => true
  | .field p _ | .transferred p => env.settled prog p
  | .index p i => env.settled prog p && ((constInt i).isSome || i matches .place (.var _)) &&
      !getterSubscript prog env (.index p i)
  | .deref .. => false

/-- Whether the argument `e` does nothing before the call that takes it: it
is a constant, or a place that the call reads. -/
def TyEnv.inert (prog : Program) (env : TyEnv) : Expr → Bool
  | .place p | .transfer p => env.settled prog p
  | .str _ | .funRef _ => true
  | e => constantArg e

/-- The order of the arguments `es` of a call, whose turns are `turns`, once
those that do something are evaluated: that of the parameters, but for the
constants, which are made last. It gives the turn of each. -/
def constantTurns (turns : List Nat) (es : List Expr) : List Nat :=
  let given := (if turns.isEmpty then List.range es.length else turns).zip (es.map madeConstant)
  let sorted (made : Bool) := ((given.filter (·.2 == made)).map (·.1)).mergeSort
  sorted false ++ sorted true

/-- Whether the call `e` converts an argument that stands before one that
does something: the conversion waits for it. One of a call whose arguments
stand in another order than the parameters (`calleeTurns`), or whose constants
do not stand last, waits for its turn. -/
def TyEnv.waits (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  let late (es : List Expr) (turned : Bool := false) : Bool :=
    let args := match e, (inferExpr prog env .unknown e).1 with
      | .method .., .call _ as => as.drop (as.length - es.length)
      | _, .call _ as | _, .method _ _ as => as
      | _, _ => []
    let converts := List.zipWith (env.convertsArg prog) es args
    let acts (e : Expr) := !madeConstant e && !env.inert prog e
    (converts.zipIdx.any fun (c, i) => c && (turned || (es.drop (i + 1)).any acts))
  if !hasConversions prog then false else
  match e with
  | .call f es => f != condCall && f != tupleCall && es.length ≥ 2 &&
      late es ((boundName? f).any fun g =>
        let ts := (calleeTurns g).1
        !ts.isEmpty && ts != constantTurns ts es)
  | .method _ _ es => es.length ≥ 2 && late es
  | _ => false

/-- The type that `v` takes first in `q[i] = v`, that of the getter, when the
setter converts the index after it, or the value once more. -/
def TyEnv.storedAs (prog : Program) (env : TyEnv) (q : Place) (i v : Expr) : Option Ty :=
  if !hasConversions prog then none else
  let t := env.placeTy prog q
  match declaredMethod prog t "__getitem__", declaredMethod prog t "__setitem__" with
  | some (_, getter), some (_, setter) =>
    match setter.params.tail, inferArgs prog env setter.params.tail [i, v] with
    | [_, prm], [i', _] =>
      if env.convertsArg prog i i' || (implicitInit? prog getter.result prm.ty).isSome then
        some getter.result
      else none
    | _, _ => none
  | _, _ => none

end MojoGrimoire.Parse
