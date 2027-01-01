import MojoGrimoire.Comptime.Reflection
import MojoGrimoire.Comptime.Apply
import MojoGrimoire.Comptime.MadeFunctions

/-!
The call `rebind[T](x)`, by which a declaration uses what is known of a
parameter, and `materialize[e]()`, which gives a constant to the running program.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The number or the vector `x` where `rebind[t](x)` stands. In the pass that checks every
declaration it is a `t` when one of the two types is a parameter
(`tests/sweep/number-generic/README.md`). -/
def reboundNumber (sc : Scope) (t u : Ty) (x : Expr) : M Expr := do
  if t == u then return x
  let st ← get
  let isOpen (t : Ty) : Bool := st.isOpenType t || t.vector?.any (·.isOpen)
  unless isOpen t || isOpen u do return ← erroneous sc (.typeMismatch t u)
  addExtra (.discard x)
  symbolFor (.other s!"rebind[{Print.tyText t}]({(norm st.table false x).key})") t

/-- The call `rebind[t](e)`, or `materialize[e]()`, if the call of `g` is one. -/
def rebindCall? (r : Reader) (sc : Scope) (g : Name) (brackets : List BracketArg) (args : List Expr) :
    M (Option Expr) := do
  if let ("materialize", [(none, e)]) := (g, brackets) then
    match ← r.meaning { sc with static := true } .unknown e with
    | .value e t => return some (← settledConstant e t)
    | .type t => return some (← erroneous sc (.typeMismatch .unknown t))
    | _ => return none
  if g != "rebind" || (sc.names.lookup g).isSome || !(← candidates g).isEmpty then return none
  let ([(none, t)], [e]) := (brackets, args) | reject sc (.arityMismatch g 1 args.length)
  let .type t ← r.meaning sc .unknown t | notType sc t
  let e ← r.expr sc e
  if let some u ← typeOf sc e then
    if u == indexTy || u == heldIndexTy then
      if t == indexTy then return some (.call mlirRebound [e])
      if !(← get).isOpenType t then return some (← erroneous sc (.typeMismatch t u))
    if [t, u].all (fun t => t == .bool || t.vector?.isSome) then return ← reboundNumber sc t u e
  some <$> rebound sc t e

end MojoGrimoire.Comptime
