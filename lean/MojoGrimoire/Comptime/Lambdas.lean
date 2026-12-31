import MojoGrimoire.Comptime.Closures
import MojoGrimoire.Comptime.Construct

/-!
Functions without a name (#937). A `lambda` that captures nothing is a plain
function, which a constant may be too, and any other one is a closure, made where the `lambda` stands.
What it leaves out of its types is what the function type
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

/-- Whether the `lambda` with the head `h` leaves out the type of a parameter or of its result. -/
def leavesTypes (h : NestedHead) : Bool := h.result == .unknown || h.params.any (·.ty == .unknown)

/-- The `lambda` `e` with what it leaves out as the function type `t`, which is
expected of it, gives it: the types of its parameters, that of its result, and what it may raise. One that
writes all its types says itself what it raises. A result that is a reference or `None` is no type for its value. -/
def withTypes (t : Ty) (e : Expr) : Expr :=
  match e.lambda?, t with
  | some (h, body), .fn all result _ =>
    let ps := all.unraised.toList
    if ps.length != h.params.length || !leavesTypes h then e else
    let typed (p : Param) (q : Option Name × Conv × Ty) : Param :=
      if p.ty == .unknown then { p with conv := q.2.1, ty := q.2.2 } else p
    let asGiven := h.result != .unknown || result == .noneType || (referenceResult? result).isSome
    let raises := Raising.ofFnTy t
    lambdaExpr { h with
      params := List.zipWith typed h.params ps
      result := if asGiven then h.result else result
      raises := if h.raises == .none && raises.written then raises else h.raises } body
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

end MojoGrimoire.Comptime
