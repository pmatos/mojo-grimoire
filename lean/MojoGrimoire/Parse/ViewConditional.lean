import MojoGrimoire.Parse.Assigned
import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Parse.InferUnpack
import MojoGrimoire.Parse.Slices

/-!
A conditional expression whose arms are views (#1225).

`xs[a:b] if c else ys[d:e]` is a view that may show the elements of either
list, so its origin joins both (`mx_ternary_*`). It is the slice of the list
that the condition chooses, with the bounds of the arm that it chooses, and
only those are evaluated: `(xs if c else ys)[(a if c else d):(b if c else e)]`. An arm
may be such a conditional itself, and may only read, `xs[a:b].as_imm()`: then the view does.
The list itself in one arm is the view of the whole list, when the other
arm shows the same list, also as a variable that holds a view of it; a view of another list has another origin, which the
list does not convert to. Two arms that are variables of one view type are
a reference to one of them, as two of any other type are
(`TyEnv.picked`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What an arm of a conditional that is a view shows: the part of `base` from `start`
to `stop`, each `none` when it is not written, which only `reads` when the arm is a
call of `as_imm`; or, for a conditional in parentheses, what `yes` or `no` shows, as `test` says. -/
inductive ViewArm where
  | shown (base : Place) (start stop : Option Expr) (reads : Bool)
  | either (test : Expr) (yes no : ViewArm)

/-- The places that the arm may show a part of. -/
def ViewArm.bases : ViewArm → List Place
  | .shown p .. => [p]
  | .either _ a b => a.bases ++ b.bases

/-- Whether a part of the arm says where it starts. -/
def ViewArm.starts : ViewArm → Bool
  | .shown _ start .. => start.isSome
  | .either _ a b => a.starts || b.starts

/-- Whether a part of the arm says where it stops. -/
def ViewArm.stops : ViewArm → Bool
  | .shown _ _ stop _ => stop.isSome
  | .either _ a b => a.stops || b.stops

/-- Whether the arm is a view that only reads in some case, and so in all. -/
def ViewArm.anyReads : ViewArm → Bool
  | .shown _ _ _ reads => reads
  | .either _ a b => a.anyReads || b.anyReads

/-- Whether the expression `e` needs no statement of its own before the one that holds it. -/
def needsNone (e : Expr) : Bool := ![condCall, chainCall, assignCall, compCall].any (Expr.names · e)

/-- The type of the elements that a view of the place `p` shows, when `p` is a
list, an array or a view of other elements than those of a text. -/
def TyEnv.shownElem? (prog : Program) (env : TyEnv) (p : Place) : Option Ty :=
  match env.placeTy prog p with
  | some (.list t) | some (.array t _) => some t
  | some (.listIter t (.view _)) => if t == .struct "$text" then none else some t
  | _ => none

/-- The origin of a view of what the place `p` holds, or of the view that it holds, when it is known. -/
def TyEnv.shownOrigin? (prog : Program) (env : TyEnv) (p : Place) : Option PointerOrigin := do
  let e : Expr := if (env.placeTy prog p).any isView then .place p else .call "Span" [.place p]
  match (env.heldElement prog (inferExpr prog env .unknown e)).2 with
  | some (.listIter _ (.held _ o)) => if o.places.isEmpty then none else some o
  | _ => none

/-- What the arms `a` and `b` of a conditional show, where `x` and `y` are what they
show as views, when these are of elements of one type, or one arm is the list that the other
is a view of. -/
def TyEnv.pairedArms? (prog : Program) (env : TyEnv) (a b : Expr) (x y : Option ViewArm) :
    Option (ViewArm × ViewArm) := do
  let whole (e : Expr) (other : Option ViewArm) : Option ViewArm := do
    let .place p := e | none
    guard ((← other).bases.all fun q => q == p || (env.shownOrigin? prog q).any (some · == env.shownOrigin? prog p))
    pure (.shown p none none false)
  let elem (arm : ViewArm) := arm.bases.head?.bind (env.shownElem? prog)
  let x' ← x <|> whole a y
  let y' ← y <|> whole b x
  guard ((← elem x') == (← elem y'))
  pure (x', y')

/-- What the arm `e` shows, when it is a slice with no step of a place that
names storage, whose bounds are `Int`s that need no statement of their own, `Span(xs)` of
one, a variable of a view, one of these as a view that only reads, or a conditional with two such arms. -/
def TyEnv.viewArm? (prog : Program) (env : TyEnv) (e : Expr) : Option ViewArm :=
  let int (b : Expr) : Bool := let r := inferExpr prog env .unknown b
    materialized r.1 r.2 == some .int && needsNone b
  let whole (p : Place) (reads : Bool) : Option ViewArm := do
    guard (env.namesStorage prog p && (env.placeTy prog p) matches some (.listIter _ (.view _)))
    pure (.shown p none none reads)
  let slice (p : Place) (reads : Bool) (m : Name) (args : List Expr) : Option ViewArm := do
    let s ← sliceOf m
    guard (s.step == .absent && env.namesStorage prog p && args.all int)
    match s.start, s.stop, args with
    | .absent, .absent, [] => pure (.shown p none none reads)
    | .given, .absent, [a] => pure (.shown p (some a) none reads)
    | .absent, .given, [b] => pure (.shown p none (some b) reads)
    | .given, .given, [a, b] => pure (.shown p (some a) (some b) reads)
    | _, _, _ => none
  -- `as_imm` has one name before inference and another one after it.
  let onlyReads (m : Name) (args : List Expr) : Bool := ["as_imm", "$reading"].contains m && args.isEmpty
  match e with
  | .method (.deref _ e) m args => do
    let .shown p start stop reads ← env.viewArm? prog e | none
    if onlyReads m args then return .shown p start stop true
    guard (start.isNone && stop.isNone)
    slice p reads m args
  | .method p m args => if onlyReads m args then whole p true else slice p false m args
  | .call "Span" [.place p] => do
    guard (env.namesStorage prog p && (env.shownElem? prog p).isSome)
    pure (.shown p none none false)
  | .call f [c, a, b] => do
    guard ((f == condCall || (env.picked prog a b).isSome) && needsNone c)
    let (x, y) ← env.pairedArms? prog a b (env.viewArm? prog a) (env.viewArm? prog b)
    pure (.either c x y)
  | .place p => whole p false
  | _ => none
  termination_by sizeOf e

/-- What the arms `a` and `b` of a conditional show, when they are views of
elements of one type, or one is the list that the other is a view of
(`TyEnv.pairedArms?`), and the conditional is no reference to one of two variables. -/
def TyEnv.viewArms? (prog : Program) (env : TyEnv) (a b : Expr) : Option (ViewArm × ViewArm) := do
  guard (env.picked prog a b).isNone
  env.pairedArms? prog a b (env.viewArm? prog a) (env.viewArm? prog b)

/-- The types of the arms `a` and `b` of a conditional, when both are lists of views, as types that name what
their views show (#1820). -/
def TyEnv.listArms? (prog : Program) (env : TyEnv) (a b : Expr) : List (Option Ty) :=
  let arms := [a, b].map fun e => (env.heldElement prog (inferExpr prog env .unknown e)).2
  if arms.all (· matches some (.list (.listIter _ (.held ..)))) then arms else []

/-- The arms of the conditional `e`, with those of one in an arm, or `e` alone. -/
def armLeaves : Expr → List Expr
  | .call "$if" [_, x, y] => armLeaves x ++ armLeaves y
  | e => [e]

/-- The type of the conditional with the arms `a` and `b`, two views of texts or two of elements of one type,
when no slice of one place stands for it: a view whose type names what either arm shows (#1820), and what
`texts` show, the views that stand for a `StaticString`. -/
def TyEnv.eitherView? (prog : Program) (env : TyEnv) (a b : Expr) (texts : List (Expr × Option Ty) := []) :
    Option Ty := do
  guard ((env.picked prog a b).isNone && (env.viewArms? prog a b).isNone)
  let arms := (armLeaves a ++ armLeaves b).map (inferExpr prog env .unknown)
  if let [some l, some m] := env.listArms? prog a b then return ← if l == m then some l else none
  let shown (t : Ty) : Option Ty := match t with
    | .listIter u (.view _) | .listIter u (.held ..) => some u
    | t => if t == staticText then some (.struct "$text") else none
  let some x := (arms.head?.bind (·.2)).bind shown | none
  guard (arms.all fun r => r.2.bind shown == some x)
  let held ← ((env.heldTogether prog (arms.filter (·.2.any isView) ++ texts)).head?.bind (·.2))
  guard (held matches .listIter _ (.held ..))
  pure held

/-- Whether an arm of the conditional with the arms `a` and `b` is a `StaticString`. -/
def TyEnv.staticArm (prog : Program) (env : TyEnv) (a b : Expr) : Bool :=
  (armLeaves a ++ armLeaves b).any fun e => (inferExpr prog env .unknown e).2 == some staticText

/-- Whether it is known what the conditional with the arms `a` and `b`, one of
them a view, gives: a reference to one of two variables, a view
(`TyEnv.viewArms?`), or no value, when the elements differ in type or only one of
the arms is a view, of a text or of another place than the list in the other
arm. What a variable of a view
shows is known when its origin is (`TyEnv.shownOrigin?`), and otherwise it may be that list. -/
def TyEnv.knownViews (prog : Program) (env : TyEnv) (a b : Expr) : Bool :=
  let shown (e : Expr) : Option Ty := (inferExpr prog env .unknown e).2
  -- A place, or one of two.
  let listed (e : Expr) : Bool := match e with
    | .place _ | .transfer _ => true
    | .call _ [_, a, b] => (env.picked prog a b).isSome
    | _ => false
  let alone (v w : Expr) : Bool := (shown v).any isView && !(shown w).any isView &&
    ((shown v).any isTextSpan ||
      listed w && (env.viewArm? prog v).any (·.bases.all fun p => !(env.placeTy prog p).any isView || (env.shownOrigin? prog p).isSome))
  let elem (e : Expr) : Option Ty := (env.viewArm? prog e).bind (·.bases.head?.bind (env.shownElem? prog))
  let unlike := (elem a).any fun t => (elem b).any (t != ·)
  unlike || [a, b].any (· matches .list .unknown _) || (env.picked prog a b).isSome || (env.viewArms? prog a b).isSome || (env.eitherView? prog a b).isSome ||
    !(env.listArms? prog a b).isEmpty || alone a b || alone b a

/-- Whether the inferred `e` is a conditional of which it is known that it gives no
value, as its arms, one of them a view, have no type in common. -/
def TyEnv.valueless (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  match e with
  | .call f [_, a, b] => f == condCall && (inferExpr prog env .unknown e).2.isNone && env.knownViews prog a b
  | _ => false

end MojoGrimoire.Parse
