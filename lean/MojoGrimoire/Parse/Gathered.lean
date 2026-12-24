import MojoGrimoire.Parse.Hoist
import MojoGrimoire.Parse.DictLoops

/-!
A list of what another iterable gives (#1891).

`List(d.keys())` holds copies of the elements that a loop over `d.keys()`
visits, in the order of the loop. A list, an array, a view and a range give
theirs at once (`MojoGrimoire.Interp.listFrom`). For the other iterables,
the dictionary with what its methods give, and `reversed` of a range, the list
is made by the loop itself, before the statement that holds the call.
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

/-- The type of the elements that a new list takes from `e` (`gatherLoop?`). -/
def TyEnv.gathered? (prog : Program) (env : TyEnv) (e : Expr) : Option Ty := do
  (← env.gatherLoop? prog gatheredName e).inner.lookup gatheredName

/-- Whether the only argument `e` of `List(e)`, or of `List[t](e)` unless `t` is `unknown`, is
an iterable that a loop visits for the list. No program that sees the moves of
the elements is one, since the loop moves them less often. -/
def TyEnv.gathers (prog : Program) (env : TyEnv) (t : Ty) (e : Expr) : Bool :=
  let sees := prog.structs.any fun sd => sd.copyInit.isSome || sd.moveInit.isSome
  !sees && (findStruct prog "List").isNone && (findFun prog "List").isNone && (env.lookup "List").isNone &&
    (env.gathered? prog e).any fun u => copyingOf prog u != .none && (t == .unknown || t == u)

/-- Makes the list of the elements of `e` (`gathers`) in a hidden variable, and
gives what stands for it. -/
def BodyScope.gather (sc : BodyScope) (e : Expr) : LowerM Expr := do
  let some u := (← get).env.gathered? sc.prog e | pure (.call "List" [e])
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
