import MojoGrimoire.Comptime.Closures
import MojoGrimoire.Comptime.Construct
import MojoGrimoire.Comptime.LambdaTypes
import MojoGrimoire.Comptime.Places
import MojoGrimoire.Comptime.OpenedHeads

/-!
Functions without a name (#937). A `lambda` that captures nothing is a plain
function, which a constant may be too, and any other one is a closure, made where the `lambda` stands. The
type of a parameter that it leaves out is the one that the function type
expected of it gives (`tests/sweep/closures-types/README.md`, point 10).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What the `lambda` with the parts `es` captures, after the errors of its head, with the head
and the body. A list may name a parameter in brackets, which is no capture. -/
def readLambda (sc : Scope) (es : List Expr) : M (NestedHead × Expr × List Captured) := do
  let some (h, body) := (Expr.call lambdaCall es).lambda? | outside "a `lambda` with no body"
  let h := typedHead (← get).source h
  if isUntyped h then reject sc (.invalidType .unknown)
  if h.origin.isSome then reject sc (.typeMismatch h.result h.result)
  let own : Capture → Bool := fun c => h.brackets.any fun p => c.target == some (.place (.var p.name))
  let h ← openedHead sc h
  pure (h, body, ← capturedBy sc ((h.captures.getD [{ mode := "imm" }]).filter (!own ·)) (exprUses h.ownNames body))

/-- One step of the reading of a `lambda`. Its result is the value of its
expression, which is not converted to a reference. One with parameters in brackets is
a closure also when it captures nothing: only a constant is a function with open
parameters (`lambdaConstant?`). -/
def lambdaStep (r : Reader) (sc : Scope) (es : List Expr) : M Expr := do
  let (h, body, cs) ← readLambda sc es
  if h.sig == {} && (h.captures == some [] || (h.captures.isNone && cs.isEmpty)) then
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
  let made : Expr := .call c ((cs.filter (!·.way.refers)).map fun v =>
    if v.way == .copy then .place v.place else .transfer v.place)
  -- Where a value is taken, the closure is copied from the place that holds it, unless `^` moves it.
  if (findStruct (← get).out c).any (·.copying == .implicit) then pure made else .place <$> heldPlaceOf made

/-- What the expression `e` is at compile time when it is a `lambda` with parameters in brackets:
a function of the program that has them open. -/
def lambdaConstant? (r : Reader) (sc : Scope) (e : Expr) (t : Ty := .unknown) : M (Option Meaning) := do
  let e := match t with
    | .struct k => withOpenTypes ((k.splitOn " with ").headD k) e
    | _ => e
  let .call "$lambda" es := e | return none
  if (← e.lambda?.mapM (openedHead sc ·.1)).all (·.sig == {}) then return none
  let (h, body, cs) ← readLambda sc es
  if let some x := cs.head? then reject sc (dynamicError (placeRoot x.place))
  pure (some (.family (← declarePlain r sc h (.inr body)) [] []))

/-- The value `e` where the type `t` is expected in the scope `sc`: each `lambda` in it has the types
that `t` gives, also when `t` names a function type. -/
def lambdaFor (r : Reader) (sc : Scope) (t : Ty) (e : Expr) : M Expr := do
  if !leavesTypes e then return withTypes t e
  let named (t : Ty) : M Ty := do
    let .struct x := t | return t
    match ← r.known { sc with static := true } (.var x) with
    | some (.type t@(.fn ..)) => pure t
    | some (.type t@(.struct k)) => pure (if isOpenFunction k then t else .struct x)
    | _ => pure t
  let t ← match t with
    | .list t => .list <$> named t
    | .array t n => (.array · n) <$> named t
    | t => named t
  if let .struct k := t then return withOpenTypes ((k.splitOn " with ").headD k) e
  pure (withTypes t e)

/-- The type `t` that the declaration of a variable or a constant with the value `e` gives, but none
where `e` is a `lambda` that `t` leaves without the types of its parameters (`withTypes`): that is
the error, whatever `t` is. -/
def expectedOf (t : Ty) (e : Option Expr) : Ty :=
  if (e.bind (·.lambda?)).any fun (h, _) => isUntyped h then .unknown else t

end MojoGrimoire.Comptime
