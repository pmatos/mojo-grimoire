import MojoGrimoire.Comptime.Closures
import MojoGrimoire.Comptime.Construct

/-!
Functions without a name (#937). A `lambda` that captures nothing is a plain
function, which a constant may be too, and any other one is a closure, made where the `lambda` stands. The
type of a parameter that it leaves out is the one that the function type
expected of it gives (`tests/sweep/closures-types/README.md`, point 10).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- One step of the reading of a `lambda`. Its result is the value of its
expression, which is not converted to a reference. -/
def lambdaStep (r : Reader) (sc : Scope) (es : List Expr) : M Expr := do
  let some (h, body) := (Expr.call lambdaCall es).lambda? | outside "a `lambda` with no body"
  if h.params.any (·.ty == .unknown) then
    reject sc (.invalidType .unknown)
  if h.origin.isSome then reject sc (.typeMismatch h.result h.result)
  let cs ← capturedBy sc (h.captures.getD [{ mode := "imm" }]) (exprUses (h.params.map (·.name)) body)
  if h.captures == some [] || (h.captures.isNone && cs.isEmpty) then
    let g ← declarePlain r sc h (.inr body)
    requestPlain r g
    return .place (.var g)
  if sc.static then
    -- A constant is a plain function.
    let some x := cs.head? | outside "a `lambda` with a list in compile-time code"
    return ← erroneous sc (dynamicError (placeRoot x.place))
  let c ← declareClosure r sc h (.inr body) cs true
  let places := ((← get).refs.lookup c).getD []
  modify fun st => { st with kept := st.kept ++ places.map (c, ·) }
  pure (.call c ((cs.filter (!·.way.refers)).map fun v =>
    if v.way == .copy then .place v.place else .transfer v.place))

/-- The `lambda` `e` with the types that the function type `t`, which is
expected of it, gives to its parameters. -/
def withTypes (t : Ty) (e : Expr) : Expr :=
  match e.lambda?, t with
  | some (h, body), .fn ps _ _ =>
    let ps : List (Option Name × Conv × Ty) := ps.toList
    if ps.length != h.params.length then e else
    let typed (p : Param) (q : Option Name × Conv × Ty) : Param :=
      if p.ty == .unknown then { p with conv := q.2.1, ty := q.2.2 } else p
    lambdaExpr { h with params := List.zipWith typed h.params ps } body
  | _, _ => e

/-- The program `p` where a `lambda` that is the default value of a parameter has the types that
the parameter gives it. -/
def withDefaultLambdas (p : Program) : Program :=
  if !p.defaults.any (·.2.any (·.2.lambda?.isSome)) then p else
  { p with defaults := p.defaults.map fun (key, ds) =>
      let ps := (defaultParams p key).1
      (key, ds.map fun (x, e) => (x, ((ps.find? (·.name == x)).map fun q => withTypes q.ty e).getD e)) }

/-- The type `t` that the declaration of a variable or a constant with the value `e` gives, but none
where `e` is a `lambda` that `t` leaves without the types of its parameters (`withTypes`): that is
the error, whatever `t` is. -/
def expectedOf (t : Ty) (e : Option Expr) : Ty :=
  if (e.bind (·.lambda?)).any fun (h, _) => h.params.any (·.ty == .unknown) then .unknown else t

/-- The function type that bounds the parameter in brackets of `sig` that the
type `t` is, if one does. -/
def boundType (sig : CtSig) (t : Ty) : Option Ty :=
  match t with
  | .struct x => do
    let q ← sig.params.find? fun q => q.name == paramName x
    q.bounds.findSome? traitType?
  | _ => none

/-- The function type `t`, where the parameters in brackets of `sig` that it names are what
the arguments `args` before the one of this type, each with the type of its parameter, tell. -/
def typeFromArguments (r : Reader) (sc : Scope) (sig : CtSig) (args : List (Ty × Expr)) (t : Ty) : M Ty := do
  let mut names : List (Name × Meaning) := []
  for p in sig.params do
    unless mentions p.name (Print.tyText t) do continue
    let some (_, e) := args.find? (·.1 == .struct p.name) | continue
    if let some u ← typeOf sc (← r.expr sc e) then names := (p.name, .type u) :: names
  if names.isEmpty then return t
  r.ty { sc with names := names ++ sc.names, static := true } t

/-- The arguments `args` of a call of one of `callees`, each with its name in
`Program.defaults`, its parameters and those in brackets, where each `lambda`
has the types that the parameter that it is for gives it. -/
def withLambdas (r : Reader) (sc : Scope) (callees : M (List (Name × List Param × CtSig))) (args : List Expr) : M (List Expr) := do
  let untyped (e : Expr) : Bool := (splitKeyword e).2.lambda?.any fun (h, _) => h.params.any (·.ty == .unknown)
  if !args.any untyped then return args
  let source := (← get).source
  let found : List (Name × List Param × CtSig) ← callees
  let filled := found.findSome? fun ((key, ps, sig) : Name × List Param × CtSig) =>
    (filledBy source key ps args).toOption.map fun (given : List (Ty × Expr)) => (sig, given)
  let some (sig, given) := filled | return args
  let filled ← given.mapM fun (t, e) => do
    if !untyped e then return (t, e)
    pure (← typeFromArguments r sc sig (given.takeWhile (·.2 != e)) ((boundType sig t).getD t), e)
  pure <| args.map fun a =>
    let (x, e) := splitKeyword a
    match filled.find? (·.2 == e) with
    | some (t, _) => x.elim (withTypes t e) (keywordArg · (withTypes t e))
    | none => a

/-- The declarations that a call of `g` may run, as `withLambdas` takes them. -/
def calleesOf (g : Name) : M (List (Name × List Param × CtSig)) := do
  let source := (← get).source
  match ← sourceStruct? g with
  | some sd => pure ((initParams sd).map fun (key, ps) => (key, ps, (signature? source g).getD {}))
  | none => do
    pure ((← candidates g).zipIdx.map fun ((_, fd, sig), k) => (overloadName g k, fd.params, sig))

/-- The methods named `m` that a call may run, as `withLambdas` takes them. -/
def methodsOf (m : Name) : M (List (Name × List Param × CtSig)) := do
  let source := (← get).source
  pure <| source.structs.flatMap fun sd =>
    ((sd.methods.filter (·.name == m)).zipIdx.map fun (fd, k) =>
      let own := (signature? source (signatureKey (some sd.name) m k)).getD {}
      let all := { own with params := own.params ++ ((signature? source sd.name).getD {}).params }
      (sd.name ++ "." ++ overloadName m k, if sd.statics.contains (overloadName m k) then fd.params else fd.params.drop 1, all))

end MojoGrimoire.Comptime
