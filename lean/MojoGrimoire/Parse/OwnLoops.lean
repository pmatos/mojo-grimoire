import MojoGrimoire.Check.ErrorTypes
import MojoGrimoire.Core.LoopNames
import MojoGrimoire.Parse.BindCalls
import MojoGrimoire.Parse.DictLoops
import MojoGrimoire.Parse.InferUnpack
import MojoGrimoire.Parse.LoopElse
import MojoGrimoire.Parse.LoopRounds
import MojoGrimoire.Parse.Raised
import MojoGrimoire.Parse.TextLoops
import MojoGrimoire.Parse.ViewTuples

/-!
Loops over the iterators of a program (#2047,
`tests/sweep/own-iterators/README.md`).

`for x in r` calls `r.__iter__()` once and then `__next__` of what this gives,
before each round. The loop ends when `__next__` raises `StopIteration`:

```
var it = r.__iter__()
while True:
    try:
        x = it.__next__()
    except:
        break
    body
```

The iterator has no name in the program. No trait is asked for. A `__next__`
that does not raise gives a loop without end. The error of the body is none of
the loop's. The element is a value of the loop's own, as one that an owned list
gives up: a hidden variable holds it until the name of the loop takes it. A
`__next__` that returns a reference is not modelled.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A declaration that is rejected with the error `err`: its type stands for
it (`indexErrorType`). -/
def failing (err : CheckError) : Stmt := .decl failedName (indexErrorType err) none

/-- The declarations of the method `m` of the struct `sd`. -/
def namedMethods (sd : StructDecl) (m : Name) : List FunDecl := sd.methods.filter (baseName ·.name == m)

/-- Why a loop cannot call the method `m` of the struct `sd`, which is the type `t`, if
it cannot: there is none, or it is static and takes no receiver. -/
def notAsked? (sd : StructDecl) (t : Ty) (m : Name) : Option CheckError :=
  let ds := namedMethods sd m
  if ds.isEmpty then some (.missingMethod t m)
  else if ds.all fun fd => sd.statics.contains fd.name && !fd.params.head?.any (·.name == "self") then
    some (.arityMismatch m 0 1)
  else none

/-- The loop over `source`, whose calls are bound, when it has the type `t` of a
struct of the program: `x` names each element, as `b` says, in the body `body`.
It comes with the name that holds the element. A struct without `__iter__` is
left to `anyLoop`. -/
def TyEnv.ownLoop? (env : TyEnv) (prog : Program) (x : Name) (source : Expr) (t : Ty)
    (b : LoopBinding) (body : List Stmt) : Option (Name × ForLoop) := do
  guard !(lacksIter prog t)
  let sd ← ownIterable? prog t
  let suffix := toString env.vars.length
  let it := iteratorName ++ suffix
  let asked := bindMethod prog env (iteratedPlace ("$ref" ++ it) source) "__iter__" []
  -- An iterator that no variable holds is not copied.
  let into := Expr.method (iteratedPlace ("$ref" ++ it) source) "$into" []
  let (start, u) := inferExpr prog env .unknown
    (match source with
      | .call f _ => if f == iterCall then source else if isIteratorTy t then into else asked
      | .place _ => asked
      | _ => if isIteratorTy t then into else asked)
  let u := u.getD .unknown
  let outer := env.push it u
  let (call, elem) := inferExpr prog outer .unknown (bindMethod prog outer (.var it) "__next__" [])
  let elem := elem.getD .unknown
  let (y, b) := nameElement x true b body
  let late := y.startsWith (lateName "")
  let (x, y) := if late then
      let x := (y.drop (lateName "").length).toString
      (x, unusedName x)
    else (y, y)
  let h := nextName ++ suffix
  let held := Place.var h
  let next := if y.startsWith (unusedName "") || y == "_" || isView elem then b.bind y elem (.transfer held)
    else b.bind y elem (.method (.transferred held) "$takeFirst" [])
  let inner := outer.push h elem
  let inner := if y == "_" then inner else
    let inner := inner.push y elem
    if b == .plain then { inner with fixed := y :: inner.fixed, loopViews := if isView elem then y :: inner.loopViews else inner.loopViews }
    else inner
  let ask := if (exprErrors prog outer call).isEmpty then [.decl h elem (some call)] else
    [.decl h elem none, .ifElse (.call "$try" []) [.assign held call] [.loopExit .breakLoop]]
  let wrong := (notAsked? sd t "__iter__") <|> do notAsked? (← ownIterable? prog u) u "__next__"
  let setup := match wrong with
    | some err => [failing err]
    | none => [.decl it u (some start)]
  let loop := ⟨setup, .bool true, ask ++ next, inner, outer⟩
  return (x, if late then loop.renamed y x else loop)

/-- The loop over `source`, whose calls are bound, with the name that holds each
element: over a struct of the program (`ownLoop?`), or over what the library has
(`libraryLoop`). -/
def TyEnv.loopOver (env : TyEnv) (prog : Program) (x : Name) (source : Expr) (b : LoopBinding)
    (body : List Stmt) : Name × ForLoop :=
  let source := env.askedSource prog source
  let (inferred, t) := env.loopSource prog source
  let t := t.getD .unknown
  match (env.referenceLoop? prog x inferred t b).map (x, ·) <|> env.ownLoop? prog x source t b body with
  | some (x, loop) =>
    let clash := if isIteratorTy t && source matches .call .. then env.clash prog (env.walkedExpr prog 64 source).1 else []
    let loop := (loop.counting x body).asking inferred body
    (x, { loop with setup := clash ++ loop.setup })
  | none =>
    let (x, b) := env.loopTuple prog x inferred t b body
    (x, ((env.libraryLoop prog x inferred t b).counting x body).asking inferred body)

/-- Whether the model covers the loop over `source`, of the type `t` of a struct of
the program: what `__iter__` gives must be such a struct too, with a `__next__` that
raises nothing but `StopIteration` and returns a value. A loop that cannot call
`__iter__` fails for that reason alone. -/
def TyEnv.ownWalkable (env : TyEnv) (prog : Program) (source : Expr) (t : Ty) : Bool :=
  let iterator := (inferExpr prog env .unknown (bindMethod prog env (iteratedPlace "$ref" source) "__iter__" [])).2
  isIteratorTy t || ((ownIterable? prog t).bind (notAsked? · t "__iter__")).isSome ||
  match iterator.filter (· != .unknown) with
    | none => true
    | some u => (ownIterable? prog u).any fun sd =>
      let env := env.push iteratorName u
      let call := (inferExpr prog env .unknown (bindMethod prog env (.var iteratorName) "__next__" [])).1
      !(namedMethods sd "__next__").isEmpty && ((notAsked? sd u "__next__").isSome ||
        !env.refResult prog call && (exprErrors prog env call).all (· == stopTy prog))

end MojoGrimoire.Parse
