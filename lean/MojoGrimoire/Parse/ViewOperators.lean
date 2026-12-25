import MojoGrimoire.Parse.Compared

/-!
The comparisons of a view (#1225). `==` and `!=` with a view on either side
are the view's methods. The other operand is a view too, or a list or an
array that a place holds, which is viewed as a whole, or a literal or a
computed list, which is taken as a list.
Two lists whose elements compare themselves are compared by a method too
(#166, #1820).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The call of the comparison method `m` of the view `v` with the operand
`r`, whose elements are expected to have the type `u`. -/
def TyEnv.viewCompared (prog : Program) (env : TyEnv) (m : Name) (u : Ty) (v : Expr)
    (r : Expr × Option Ty) : Expr × Option Ty :=
  let p := match v with
    | .place p => p
    | e => .deref "$refView" e
  let (e, t) := r
  if takenAsList e t then
    let e := if e matches .list .unknown _ then (env.retype prog (.list u) e).1 else e
    (.method p (m ++ "$list") [e], some .bool)
  else (.method p m [(given (.listIter u (.view .inferred)) r).1], some .bool)

/-- The comparison `op` of the inferred operands `a` and `b`, one of them a
view. A list or an array on the left is viewed as a whole. A literal there
is the operand of the view on the right: its elements are evaluated first,
so one that is not `foldable` is left to the checks of the subset. -/
def TyEnv.viewComparison (prog : Program) (env : TyEnv) (op : BinOp) (a b : Expr × Option Ty) :
    Option (Expr × Option Ty) := do
  guard (op == .eq || op == .ne)
  guard !(a.2.any isTextSpan || b.2.any isTextSpan)
  let m := binaryMethod op
  match a, b with
  | (e, some (.listIter u (.view _))), _ => env.viewCompared prog m u e b
  | (e, some t), (e', some (.listIter u (.view _))) =>
    if e matches .list .. then
      let .list _ es := e | none
      guard (es.all foldable)
      env.viewCompared prog m u e' a
    else
      guard (viewable t (.listIter u (.view .inferred)))
      env.viewCompared prog m u (wholeView e) b
  | _, _ => none

/-- The comparison `op` of the inferred operands `a` and `b`, one of them a list
or an array of views of a text or of pointers (`holdsCompared`, `ordersPointers`): the method of the left one. A literal takes the type of the other operand. -/
def TyEnv.listComparison (prog : Program) (env : TyEnv) (op : BinOp) (a b : Expr × Option Ty) :
    Option (Expr × Option Ty) := do
  let literal (r : Expr × Option Ty) : Bool := r.1 matches .list .unknown _
  let t ← if literal a && !literal b then b.2 else a.2
  guard ((op == .eq || op == .ne) && holdsCompared t || compares op && ordersPointers t)
  let typed (r : Expr × Option Ty) : Expr := if literal r then (env.retype prog t r.1).1 else (given t r).1
  let p := match typed a with
    | .place p => p
    | e => .deref "$refView" e
  pure (.method p (binaryMethod op) [typed b], some .bool)

end MojoGrimoire.Parse
