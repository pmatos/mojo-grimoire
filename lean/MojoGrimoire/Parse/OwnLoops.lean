import MojoGrimoire.Check.ErrorTypes
import MojoGrimoire.Core.LoopNames
import MojoGrimoire.Parse.BindCalls
import MojoGrimoire.Parse.DictLoops
import MojoGrimoire.Parse.InferUnpack
import MojoGrimoire.Parse.LoopElse
import MojoGrimoire.Parse.LoopRounds
import MojoGrimoire.Parse.PointerTemps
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
gives up: a hidden variable holds it until the name of the loop takes it. Of a
`__next__` that returns a reference the hidden variable holds a pointer, and the
name is bound to its target, as to an element of a borrowed list.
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

/-- Whether a value of the type `u`, which `__iter__` returned, has no method `__next__`. -/
def stepless (prog : Program) (u : Ty) : Bool :=
  match ownIterable? prog u with
  | some sd => (namedMethods { sd with methods := prog.ownMethods sd } "__next__").isEmpty
  | none => lacksIter prog u || u matches .string | .list _ | .array ..

/-- The statements that ask for the element `call` before each round, and those that
bind it to the name `x` as `b` says, when `call` returns a reference to a value of the
type `elem`: the variable `h` points to what it refers to. The result has the types in
scope in the body, where a plain name may not change and `for ref` follows the origin. -/
def TyEnv.referredElement (outer : TyEnv) (prog : Program) (h x : Name) (b : LoopBinding)
    (call : Expr) (elem : Ty) : List Stmt × List Stmt × TyEnv :=
  let (made, t) := inferExpr prog outer .unknown (pointerMade call)
  let t := match b, t with
    | .plain, some (.listIter u (.pointer _ o)) => .listIter u (.pointer .reading o)
    | _, t => t.getD .unknown
  let ask := if (exprErrors prog outer call).isEmpty then [.decl h t (some made)] else
    [.decl h t none, .ifElse (.call "$try" []) [.assign (.var h) made] [.loopExit .breakLoop]]
  let inner := outer.push h t
  let target := Expr.method (.var h) "__getitem__" []
  if x == "_" then (ask, [], inner)
  else if b == .var then (ask, [.decl x elem (some target)], inner.push x elem)
  else
    let named := inner.push x elem
    let fixed := if b == .ref && outer.mutableAt prog call then named.fixed else x :: named.fixed
    (ask, [.refDecl x target], { named with fixed, localRefs := x :: named.localRefs })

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
  let place := iteratedPlace ("$ref" ++ it) source
  let asked (p : Place) := bindMethod prog env p "__iter__" []
  -- An iterator that no variable holds is not copied.
  let given? := match source with
    | .place _ => none
    | .call f _ => if f == iterCall then some source else if isIteratorTy t then some (.method place "$into" []) else none
    | _ => if isIteratorTy t then some (.method place "$into" []) else none
  -- An iterator that refers to a value that no variable holds keeps it, and only reads it.
  let kept := given?.isNone && env.pointsToValue prog (asked place)
  let root := "$iterable" ++ suffix
  let env := if kept then env.push root t else env
  let (start, u) := inferExpr prog env .unknown (if kept then
    env.readingValue prog true [] (bindMethod prog env (.var root) "__iter__" [])
    else given?.getD (asked place))
  let u := u.getD .unknown
  let outer := env.push it u
  let (call, elem) := inferExpr prog outer .unknown (bindMethod prog outer (.var it) "__next__" [])
  let elem := elem.getD .unknown
  -- A view that the element holds is read as one (`heldShown`), which is no reference to the element.
  let byRef := outer.refResult prog call && !(call matches .method _ "$seen" _)
  let (y, b) := nameElement x (!byRef) b body
  let late := y.startsWith (lateName "")
  let (x, y) := if late then
      let x := (y.drop (lateName "").length).toString
      (x, unusedName x)
    else (y, y)
  let h := nextName ++ suffix
  let held := Place.var h
  let next := if (y.startsWith (unusedName "") || y == "_" || isView elem) && conformsTo prog elem "Movable" then b.bind y elem (.transfer held)
    else b.bind y elem (.method (.transferred held) "$takeFirst" [])
  let inner := outer.push h elem
  let inner := if y == "_" then inner else
    let inner := inner.push y elem
    if b == .plain then { inner with fixed := y :: inner.fixed, loopViews := if isView elem then y :: inner.loopViews else inner.loopViews }
    else inner
  let ask := if (exprErrors prog outer call).isEmpty then [.decl h elem (some call)] else
    [.decl h elem none, .ifElse (.call "$try" []) [.assign held call] [.loopExit .breakLoop]]
  let (ask, next, inner) := if byRef then outer.referredElement prog h y b call elem else (ask, next, inner)
  let setup := match notAsked? sd t "__iter__" with
    | some err => [failing err]
    | none => (if kept then [.decl root t (some source)] else []) ++
      if stepless prog u then [.discard start, failing (.missingMethod u "__next__")] else
      match (ownIterable? prog u).bind (notAsked? · u "__next__") with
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
    let loop := (loop.counting prog x body).asking inferred body
    (x, { loop with setup := clash ++ loop.setup })
  | none =>
    let (x, b) := env.loopTuple prog x inferred t b body
    (x, ((env.libraryLoop prog x inferred t b).counting prog x body).asking inferred body)

/-- Whether the model covers the loop over `source`, of the type `t` of a struct of
the program: what `__iter__` gives must be such a struct too, with a `__next__` that
raises nothing but `StopIteration`. A loop that cannot call
`__iter__`, or whose iterator has no `__next__`, fails for that reason alone. -/
def TyEnv.ownWalkable (env : TyEnv) (prog : Program) (source : Expr) (t : Ty) : Bool :=
  let iterator := (inferExpr prog env .unknown (bindMethod prog env (iteratedPlace "$ref" source) "__iter__" [])).2
  isIteratorTy t || ((ownIterable? prog t).bind (notAsked? · t "__iter__")).isSome ||
  match iterator.filter (· != .unknown) with
    | none => true
    | some u => stepless prog u || (ownIterable? prog u).any fun sd =>
      let env := env.push iteratorName u
      let call := (inferExpr prog env .unknown (bindMethod prog env (.var iteratorName) "__next__" [])).1
      (notAsked? sd u "__next__").isSome || (exprErrors prog env call).all (· == stopTy prog)

end MojoGrimoire.Parse
