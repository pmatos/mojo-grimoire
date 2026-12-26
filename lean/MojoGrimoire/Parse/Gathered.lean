import MojoGrimoire.Parse.Hoist
import MojoGrimoire.Parse.DictLoops
import MojoGrimoire.Parse.Handlers
import MojoGrimoire.Parse.OwnLoops

/-!
A list of what another iterable gives (#1891).

`List(d.keys())` holds copies of the elements that a loop over `d.keys()`
visits, in the order of the loop. A list, an array, a view and a range give
theirs at once (`MojoGrimoire.Interp.listFrom`). For the other iterables,
the dictionary with what its methods give, and `reversed` of a range, the list
is made by the loop itself, before the statement that holds the call.

So is the list of the elements of a struct of the program that is `Iterable`
(`tests/sweep/own-iterators/README.md`). `List(r)` first asks for an iterator to
learn how many elements to expect, from its `bounds`, and drops it. Then it walks
a second one. It moves each element that `__next__` returns, copies one that it
returns a reference to, and lets `r` live to the end of the walk.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The loop over the iterable `e` whose elements a new list takes, with the
variable `x` for each: `e` is a dictionary, what one of its methods gives, or
`reversed` of a range. -/
def TyEnv.gatherLoop? (prog : Program) (env : TyEnv) (x : Name) (e : Expr) : Option ForLoop :=
  let e := bindExpr prog env e
  env.dictLoop? prog (inferExpr prog env .unknown) x e .plain <|> do
    let (e, t) := inferExpr prog env .unknown e
    let .call f _ := e | none
    guard (iteratorCallee? f == some "reversed" || f == reversedArgument)
    return env.forLoop prog x e (← t) .plain

/-- The name of the variable that holds each element of a list as it is made. -/
def gatheredName : Name := "$gathered"

/-- The type of `e` when it is a struct of the program that is `Iterable`. -/
def TyEnv.ownGathered? (prog : Program) (env : TyEnv) (e : Expr) : Option Ty := do
  let e := env.askedSource prog (bindExpr prog env e)
  let t ← (env.loopSource prog e).2
  let _ ← ownIterable? prog t
  guard (!isIteratorTy t && conformsTo prog t "Iterable")
  return t

/-- The loop over `e` (`ownGathered?`) that puts each element in the list `h`. -/
def TyEnv.ownGatherLoop (prog : Program) (env : TyEnv) (h : Name) (e : Expr) : ForLoop × List Stmt :=
  let e := bindExpr prog env e
  let put (a : Expr) := [Stmt.expr (.method (.var h) "append" [a])]
  let x := Place.var gatheredName
  -- An element passes through two calls on its way to the list.
  let passed (u : Ty) : List Stmt := if movesLoudly prog u then
      let (y, z) := (gatheredName ++ "1", gatheredName ++ "2")
      [.decl y u (some (.transfer x)), .decl z u (some (.transfer (.var y)))] ++ put (.transfer (.var z))
    else put (.transfer x)
  let read := (env.loopOver prog gatheredName e .plain (put (.place x))).2
  if read.next.any (· matches .refDecl ..) then
    let copied := ((read.inner.lookup gatheredName).any (copyingOf prog · == .explicit))
    (read, put (if copied then .copy x else .place x))
  else
    let owned := (env.loopOver prog gatheredName e .var (put (.transfer x))).2
    (owned, passed ((owned.inner.lookup gatheredName).getD .unknown))

/-- The type of the elements that a new list takes from `e` (`gatherLoop?`, `ownGathered?`). -/
def TyEnv.gathered? (prog : Program) (env : TyEnv) (e : Expr) : Option Ty :=
  if (env.ownGathered? prog e).isSome then (env.ownGatherLoop prog gatheredName e).1.inner.lookup gatheredName
  else do (← env.gatherLoop? prog gatheredName e).inner.lookup gatheredName

/-- Whether the only argument `e` of `List(e)`, or of `List[t](e)` unless `t` is `unknown`, is
an iterable that a loop visits for the list. No program that sees the moves of
the elements is one, since the loop moves them less often. Nor is one that gives the keys of a type
parameter (`givesKeys`). -/
def TyEnv.gathers (prog : Program) (env : TyEnv) (t : Ty) (e : Expr) : Bool :=
  let sees := prog.structs.any fun sd => sd.copyInit.isSome || sd.moveInit.isSome
  (!sees || (env.ownGathered? prog e).isSome) &&
    !(inferExpr prog env .unknown e).2.any (givesKeys prog) &&
    (findStruct prog "List").isNone && (findFun prog "List").isNone && (env.lookup "List").isNone &&
    (env.gathered? prog e).any fun u => copyingOf prog u != .none && (t == .unknown || t == u)

/-- Makes the list of the elements, of the type `u`, of the program's own iterable `e` of
the type `t` in a hidden variable, and gives what stands for it. -/
def BodyScope.gatherOwn (sc : BodyScope) (t u : Ty) (e : Expr) : LowerM Expr := do
  let source ← match e with
    | .place p => sc.keepPlace p
    | .transfer p => pure p
    | e => do
      let r ← hiddenName
      sc.emit (.decl r t (some e))
      pure (.var r)
  let env := (← get).env
  let (first, w) := inferExpr sc.prog env .unknown (bindMethod sc.prog env source "__iter__" [])
  let sized := (w.bind (ownIterable? sc.prog)).any fun sd => !(namedMethods sd "bounds").isEmpty
  sc.emit (.discard (if sized then bindMethod sc.prog env (iteratedPlace "$ref$bounds" first) "bounds" [] else first))
  let h ← hiddenName
  sc.emit (.decl h (.list u) (some (.list (.list u) [])))
  let outer ← get
  let (loop, puts) := outer.env.ownGatherLoop sc.prog h (.place source)
  set { env := loop.inner, done := [] : Lowering }
  puts.forM sc.emit
  let inner := (← get).done.reverse
  set { env := loop.outer, done := .whileLoop loop.more (loop.next ++ inner) :: loop.setup.reverse ++ outer.done : Lowering }
  sc.emit (.discard (.place source))
  sc.heldValue h

/-- Makes the list of the elements of `e` (`gathers`) in a hidden variable, and
gives what stands for it. -/
def BodyScope.gather (sc : BodyScope) (e : Expr) : LowerM Expr := do
  let some u := (← get).env.gathered? sc.prog e | pure (.call "List" [e])
  if let some t := (← get).env.ownGathered? sc.prog e then return ← sc.gatherOwn t u e
  let h ← hiddenName
  sc.emit (.decl h (.list u) (some (.list (.list u) [])))
  let outer ← get
  let some loop := outer.env.gatherLoop? sc.prog gatheredName e | pure (.call "List" [e])
  set { env := loop.inner, done := [] : Lowering }
  let x := Place.var gatheredName
  sc.emit (.expr (.method (.var h) "append" [if copyingOf sc.prog u == .explicit then .copy x else .place x]))
  let inner := (← get).done.reverse
  set { env := loop.outer, done := .whileLoop loop.more (loop.next ++ inner) :: loop.setup.reverse ++ outer.done : Lowering }
  sc.heldValue h

end MojoGrimoire.Parse
