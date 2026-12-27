import MojoGrimoire.Elab.LoadUses
import MojoGrimoire.Elab.TryEarly

/-!
Building a value in place in an element or through a reference.

An assignment of a value that a call, a method call, an initializer or a
copy builds in place ends the value it replaces once the operation's
operands are read, before it runs: the compiler builds the new value
there. For an element of a list or an array, that is the old element; for
`r = e` through a reference bound with `ref`, the value `r` points to, and for `r.x = e` its field. That
is so unless the operation reads by reference a place that overlaps the old
value, or a place that holds it, which keeps it alive to the store; then
the old value dies when the new one is stored. So it does when the
operation is declared `raises`: if it raises, the old value stays.
A value copied from the reference that a call returns is built there once the
call is done, and the old value dies between the two, if the call did not raise.
`MojoGrimoire.Elab.Elaborate` adds the drop to the assignment's value.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The operation `e`, which destroys the value in the place `p` too once
its operands are read, the last of what dies then. -/
def addPre (e : Expr) (p : Place) : Expr :=
  match e with
  | .withDrops x pre early post => .withDrops x (outerOnly (pre ++ [p])) early post
  | e => .withDrops e [p] [] []

/-- The operation `e`, which destroys the value in the place `p` too once it
is done, the last of what dies then. -/
def addPost (e : Expr) (p : Place) : Expr :=
  match e with
  | .withDrops x pre early post => .withDrops x pre early (post ++ [p])
  | e => .withDrops e [] [] [p]

/-- The places the operand `e` reads by reference, with whether it is
passed by value `m`: the place of a place operand, expanded through the
references it goes through; the places that a call or a method returning a
reference points into; a nested literal `[x]` of type `Int` like `x`. -/
def borrowOf (ctx : Ctx) (e : Expr) (m : Bool) : List Place × Bool :=
  match e with
  | .place p => ((expandPlace ctx.prog ctx.sl ctx.env p).map (·.place), m)
  | .list .int [x] => borrowOf ctx x true
  | .call .. | .method .. | .withDrops .. => ((refPlaces ctx.prog ctx.sl ctx.env e).map (·.place), m)
  | _ => ([], m)

/-- The operands among `es` that are not passed by value, with the places
they read by reference, as `ms` says. -/
def borrowArgs (ctx : Ctx) : List Expr → List Bool → List (List Place × Bool)
  | [], _ => []
  | e@(.temp _ (.list .int [inner])) :: es, ms =>
    borrowOf ctx inner true :: borrowOf ctx e (ms.headD false) :: borrowArgs ctx es ms.tail
  | e :: es, ms => borrowOf ctx e (ms.headD false) :: borrowArgs ctx es ms.tail

/-- The places that a call of the signature `sig` reads by reference, given
its arguments, the receiver of a method first: those of the places among
them and of the references they return (`byRefPlaces`). -/
def byRefPlaces (ctx : Ctx) (sig : Signature) (args : List Expr) : List Place :=
  ((borrowArgs ctx args (sig.allParams.map (readsOnce ctx.prog))).filter (!·.2)).foldl
    (fun acc d => union acc d.1) []

/-- The places that the value `e` of an assignment reads while it builds the
new value in place, `none` when it builds none there: a copy, `.copy p` or
of the place `p` itself, reads `p`, and a call or a method that returns a dropped value
that is no reference reads its by-reference arguments (`byRefPlaces`). -/
def buildPlaces (ctx : Ctx) (e : Expr) : Option (List Place) :=
  match e with
  | .copy p | .place p =>
    match placeTyOf ctx.prog ctx.env p with
    | some t => if builtInPlace t then some ((expandPlace ctx.prog ctx.sl ctx.env p).map (·.place)) else none
    | none => none
  | e =>
    match refCallee ctx.prog ctx.env e with
    | some (sig, args) =>
      if sig.origin.isNone && builtInPlace sig.result then some (byRefPlaces ctx sig args) else none
    | none => none

/-- The places that the reference which the call `e` returns points into, when
an assignment copies a value from it that needs destruction, and `none` for
any other expression. -/
def copiedReferent (ctx : Ctx) (e : Expr) : Option (List Place) := do
  let (sig, _) ← refCallee ctx.prog ctx.env e
  if sig.origin.isSome && builtInPlace sig.result then
    some ((refPlaces ctx.prog ctx.sl ctx.env e).map (·.place))
  else none

/-- Whether the operation `e`, a call, a method or an initializer, is
declared `raises`, a callee the program does not declare among them. -/
def opRaises (prog : Program) (env : TyEnv) : Expr → Bool
  | .call f _ => (findCallee prog f).elim (callRaises prog f) (·.raises)
  | .method p m args => match placeTyOf prog env p with
    | some (.struct s) => (findCallee prog (methodCallee s m)).any (·.raises)
    | some (.listIter _ (.pointer ..)) | some (.listIter _ (.held ..)) => false
    | _ => methodRaises prog m args
  | .withDrops e .. => opRaises prog env e
  | _ => false

/-- The places that an assignment to `p` replaces the value of: those a
reference bound with `ref` may point into, or the places that an element or a
field of what a reference points to names, each reference among them replaced by the places it may point into. Any
other place is a whole slot, which the assignment defines, or a field of a variable,
whose old value dies where `elabAssign` places it. -/
def replacePlaces (ctx : Ctx) (p : Place) : Option (List Place) :=
  match p with
  | .var x => (ctx.sl.binds.lookup x).map (·.map (·.place))
  | p => if splitPlace.indexed p || (ctx.sl.binds.lookup (splitPlace p).1).isSome then some ((expandPlace ctx.prog ctx.sl ctx.env p).map (·.place)) else none

/-- Whether the old value in the place `p` dies before `e` builds the new one
there from the places `qs`: no place that `p` replaces overlaps one of `qs`, and `e` cannot
raise, unless it is `copied` from what `e` returns, once `e` is done. -/
def diesFirst (ctx : Ctx) (p : Place) (e : Expr) (qs : List Place) (copied : Bool := false) : Bool :=
  (replacePlaces ctx p).any fun bs =>
    (copied || !opRaises ctx.prog ctx.env e) && qs.all fun q => bs.all (apartPlaces ctx.prog ctx.env · q)

/-- The elaboration `e'` of the value `e` of an assignment to the place `p`.
When `e` builds a dropped value in place, as a call, a method, an
initializer or a copy does, the compiler builds that value in the place
that `p` replaces: the old value there dies once the operands that `e`
reads are read, before it runs, the last of what dies then (#251, #444,
#309). That is so unless `e` reads by reference a place that `p` may
overlap, or one that holds it: then the old value dies when the new value
is stored, as it does when `e` builds nothing in place (`apartPlaces`), and
when the operation may raise (`opRaises`): the old value then outlives it,
and stays when it raises. When `e` returns a reference, the value is copied
from there once the call is done, and the old value dies between the two
(`copiedReferent`). -/
def buildInPlace (ctx : Ctx) (p : Place) (e e' : Expr) : Expr :=
  match buildPlaces ctx e, copiedReferent ctx e with
  | some qs, _ => if diesFirst ctx p e qs then addPre e' p else e'
  | none, some qs =>
    if !diesFirst ctx p e qs true then e'
    else if opRaises ctx.prog ctx.env e then .withDrops (.withDrops e' [] [] []) [] [p] []
    else addPost e' p
  | none, none => e'

end MojoGrimoire.Elab
