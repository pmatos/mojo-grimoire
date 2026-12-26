import MojoGrimoire.Parse.OpenOptionals

/-!
The loop that a `for` over an iterable becomes (#1825): what it does before each
round, how it finds its next element, and the name that this element gets. The steps
of an iterator are in `MojoGrimoire.Parse.Iterators`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The statements that give the element `e` of the type `t`, which the loop
made, to the name `x`, as `b` says, by way of the variable `h`. A plain name
takes it as it is, and may not change; `ref` names a value that nothing else holds. -/
def namedElement (h : Name) (b : LoopBinding) (x : Name) (t : Ty) (e : Expr) : List Stmt :=
  if b == .plain && !x.startsWith (unusedName "") && x != "_" then
    [.decl h t (some e),
      .decl x t (some (.method (.transferred (.var h)) "$takeFirst" []))]
  else ownElement h (if b == .ref then .var else b) x t e

/-- The loop `loop`, whose plain name `x` no assignment changes when it stands
for a view or for a value that a text was cut into (#1820). -/
def ForLoop.plain (loop : ForLoop) (h x : Name) : ForLoop :=
  match loop.next with
  | [.decl y t (some e@(.method _ "$element" _))] => { loop with next := namedElement h .plain y t e }
  | _ =>
    if (loop.inner.lookup x).any isView then { loop with inner := { loop.inner with loopViews := x :: loop.inner.loopViews } }
    else loop

/-- What a `for` does before each round and to find its next element, as
`containerLoop` says, also over an iterator that another makes: the loop then
owns what each round takes. Before one over a place that two arguments share
(`TyEnv.clash`) stands what no program may do either, and
before one over a value with no `__iter__` the call of that method. An optional value of
a type parameter has a loop of its own (`TyEnv.openLoop`). -/
def TyEnv.anyLoop (env : TyEnv) (prog : Program) (x : Name) (source : Expr) (t : Ty)
    (b : LoopBinding := .plain) : ForLoop :=
  if lacksIter prog t || source matches .funRef _ then
    let loop := env.valueLoop prog x source t b
    { loop with setup := [.expr (.call (missingIter (Print.tyText t)) [source])] }
  else if let some u := openHeld? prog t then env.openLoop prog x source t u b
  else match (iteratorElement? prog t).bind fun _ => env.steps prog 64 [] source t with
  | none =>
    let loop := env.valueLoop prog x source t b
    if b == .plain && x != "_" then loop.plain env.elementName x else loop
  | some s =>
    let inner := s.names.reverse.foldl (init := s.env) fun env (y, u) => env.push y u
    ⟨env.clash prog source ++ s.setup, s.more, s.take ++ namedElement s.env.elementName b x s.elem s.got,
      if b == .plain then { inner.push x s.elem with fixed := x :: inner.fixed } else inner.push x s.elem, s.env⟩

/-- What a `for` does, as `anyLoop` says. An element for a name that only a
part of the body uses that may not run (`lateName`) is made first and then
moved into its variable, as one that nothing uses is. -/
def TyEnv.forLoop (env : TyEnv) (prog : Program) (x : Name) (source : Expr) (t : Ty)
    (b : LoopBinding := .plain) : ForLoop :=
  let y := if x.startsWith (lateName "") then (x.drop (lateName "").length).toString else x
  let z := if x == y then x else unusedName y
  ((env.anyLoop prog z source t b).renamed z y).functions prog t y

end MojoGrimoire.Parse
