import MojoGrimoire.Parse.Assigned
import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Parse.InferUnpack
import MojoGrimoire.Parse.Slices

/-!
A conditional expression whose arms are views (#1225).

`xs[a:b] if c else ys[d:e]` is a view that may show the elements of either
list, so its origin joins both (`mx_ternary_*`). It is the slice of the list
that the condition chooses, with the bounds of the arm that it chooses, and
only those are evaluated: `(xs if c else ys)[(a if c else d):(b if c else e)]`.
The list itself in one arm is the view of the whole list, when the other
arm shows the same list; a view of another list has another origin, which the
list does not convert to. Two arms that are variables of one view type are
a reference to one of them, as two of any other type are
(`TyEnv.picked`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- An arm of a conditional that is a view: the part of `base` from `start`
to `stop`, each `none` when it is not written. -/
structure ViewArm where
  base : Place
  start : Option Expr
  stop : Option Expr

/-- What the arm `e` shows, when it is a slice with no step of a place that
names storage, whose bounds are `Int`s that need no statement of their own, or a variable of
a view. -/
def TyEnv.viewArm? (prog : Program) (env : TyEnv) (e : Expr) : Option ViewArm := do
  let int (b : Expr) : Bool := let r := inferExpr prog env .unknown b
    materialized r.1 r.2 == some .int && ![condCall, chainCall, assignCall, compCall].any (Expr.names · b)
  match e with
  | .method p m args =>
    let s ← sliceOf m
    guard (s.step == .absent && env.namesStorage prog p && args.all int)
    match s.start, s.stop, args with
    | .absent, .absent, [] => pure ⟨p, none, none⟩
    | .given, .absent, [a] => pure ⟨p, some a, none⟩
    | .absent, .given, [b] => pure ⟨p, none, some b⟩
    | .given, .given, [a, b] => pure ⟨p, some a, some b⟩
    | _, _, _ => none
  | .place p =>
    guard (env.namesStorage prog p && (env.placeTy prog p) matches some (.listIter _ (.view _)))
    pure ⟨p, none, none⟩
  | _ => none

/-- The type of the elements that a view of the place `p` shows, when `p` is a
list, an array or a view of other elements than those of a text. -/
def TyEnv.shownElem? (prog : Program) (env : TyEnv) (p : Place) : Option Ty :=
  match env.placeTy prog p with
  | some (.list t) | some (.array t _) => some t
  | some (.listIter t (.view _)) => if t == .struct "$text" then none else some t
  | _ => none

/-- What the arms `a` and `b` of a conditional show, when they are views of
elements of one type, or one is the list that the other is a view of. -/
def TyEnv.viewArms? (prog : Program) (env : TyEnv) (a b : Expr) : Option (ViewArm × ViewArm) := do
  guard (env.picked prog a b).isNone
  let whole (e : Expr) (other : Option ViewArm) : Option ViewArm := do
    let .place p := e | none
    guard ((← other).base == p)
    pure ⟨p, none, none⟩
  let x := env.viewArm? prog a
  let y := env.viewArm? prog b
  let x ← x <|> whole a y
  let y ← y <|> whole b x
  guard ((← env.shownElem? prog x.base) == (← env.shownElem? prog y.base))
  pure (x, y)

/-- Whether it is known what the conditional with the arms `a` and `b`, one of
them a view, gives: a reference to one of two variables, a view
(`TyEnv.viewArms?`), or no value, when the elements differ in type or only one of
the arms is a view, of a text or of another place than the list in the other
arm. What a variable of a view
shows is not known here, so it may be that list. -/
def TyEnv.knownViews (prog : Program) (env : TyEnv) (a b : Expr) : Bool :=
  let shown (e : Expr) : Option Ty := (inferExpr prog env .unknown e).2
  let alone (v w : Expr) : Bool := (shown v).any isView && !(shown w).any isView &&
    ((shown v).any isTextSpan ||
      w matches .place _ && (env.viewArm? prog v).any fun arm => !(env.placeTy prog arm.base).any isView)
  let elem (e : Expr) : Option Ty := (env.viewArm? prog e).bind (env.shownElem? prog ·.base)
  let unlike := (elem a).any fun t => (elem b).any (t != ·)
  unlike || (env.picked prog a b).isSome || (env.viewArms? prog a b).isSome || alone a b || alone b a

/-- Whether the inferred `e` is a conditional of which it is known that it gives no
value, as its arms, one of them a view, have no type in common. -/
def TyEnv.valueless (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  match e with
  | .call f [_, a, b] => f == condCall && (inferExpr prog env .unknown e).2.isNone && env.knownViews prog a b
  | _ => false

end MojoGrimoire.Parse
