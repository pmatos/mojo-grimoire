import MojoGrimoire.Parse.ChainPlaces
import MojoGrimoire.Parse.InferElements
import MojoGrimoire.Parse.StructSlices
import MojoGrimoire.Parse.InferStmt
import MojoGrimoire.Parse.TemplateParts
import MojoGrimoire.Parse.UnreadPlaces
import MojoGrimoire.Parse.WholeValues
import MojoGrimoire.Parse.WrongTargets

/-!
Type inference for one statement that holds no block, where it stands in
its block: a statement of a pattern stands for several (`inferUnpack`,
`TyEnv.takeElement`), an
assignment to a slice for a call (`inferWrites`), a
write saves what its place evaluates (`bindTargets`), a place alone stands for
what runs to name it (`namedPlace?`), and a `return` in a
function whose result is an `out` parameter initializes that parameter.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What the inference of the statements of a function's body needs beside
the types in scope: the program, the type expected of a returned value, and
the `out` parameter that is the result, if any. -/
structure BodyScope where
  prog : Program
  result : Ty
  out : Option Name
  /-- Whether the places that the statement at hand, a pattern, assigns to
  keep their indices already (`keptTargets`). -/
  kept : Bool := false

/-- The place `p[i]` of a pointer that the place written lies in, and how the
written place lies in it. -/
def offsetTarget (prog : Program) (env : TyEnv) : Place → Option (Place × (Place → Place))
  | .index p i =>
    if (env.placeTy prog p).any namesPlaces then some (.index p i, id)
    else (offsetTarget prog env p).map fun (q, part) => (q, fun r => .index (part r) i)
  | .field p f => (offsetTarget prog env p).map fun (q, part) => (q, fun r => .field (part r) f)
  | .transferred p => (offsetTarget prog env p).map fun (q, part) => (q, fun r => .transferred (part r))
  | .var _ | .deref .. => none

/-- The view whose type names its origin that the place written is an element of,
the index of that element, and how the place lies in the view, given the index. -/
def heldTarget (prog : Program) (env : TyEnv) : Place → Option (Place × Expr × (Expr → Place → Place))
  | .index p i =>
    if (env.placeTy prog p).any isHeldView then some (p, i, fun i r => .index r i)
    else (heldTarget prog env p).map fun (q, j, part) => (q, j, fun j r => .index (part j r) i)
  | .field p f => (heldTarget prog env p).map fun (q, j, part) => (q, j, fun j r => .field (part j r) f)
  | .transferred p => (heldTarget prog env p).map fun (q, j, part) => (q, j, fun j r => .transferred (part j r))
  | .var _ | .deref .. => none

/-- `bindTarget`, where a write to the target of a pointer finds the target
first, once (#1822): an augmented assignment, and any other to the place
`p[i]` of a value that is no literal, since the offset is read before it. A
write to an element of a view that a struct holds calls what the index calls,
and then reads the view, which outlives the struct (#1225). -/
def bindPointed (prog : Program) (env : TyEnv) (s : Stmt) : Option (List Stmt × Stmt × (Stmt → Stmt)) :=
  let first (write : Place → Stmt) (r : Expr × (Place → Place)) :=
    let x := "$refOffset" ++ toString env.vars.length
    (x, r.1, write (r.2 (.var x)))
  let offset (p : Place) (write : Place → Stmt) :=
    (offsetTarget prog env p).map fun (q, part) => first write (.place q, part)
  let held (p : Place) (write : Place → Stmt) : Option (List (Name × Expr) × Stmt) :=
    (heldTarget prog env p).map fun (q, i, part) =>
      let saved := "$offset" ++ toString env.vars.length
      let calls := exprRunsCall i
      let (x, e, s) := first write (.method q heldShown [], part (if calls then .place (.var saved) else i))
      ((if calls then [(saved, i)] else []) ++ [(x, e)], s)
  let held : Option (List (Name × Expr) × Stmt) := match s with
    | .assign p rhs => held p (.assign · rhs)
    | .expr (.call f [.place p, rhs]) =>
      if !augOps.any (·.1 == f) then none else held p fun q => .expr (.call f [.place q, rhs])
    | _ => none
  let pointed := match s with
    | .assign p rhs => if rhs matches .int _ | .num _ | .bool _ | .str _ then none else offset p (.assign · rhs)
    | .expr (.call f [.place p, rhs]) =>
      if !augOps.any (·.1 == f) then none else
      let write (q : Place) := Stmt.expr (.call f [.place q, rhs])
      match targetCall p with
      | some (x, e@(.method q _ [])) =>
        if (env.placeTy prog q).any namesPlaces && env.refResult prog e then
          some (x, e, write (rebase (.var x) p)) else none
      | _ => offset p write
    | _ => none
  match held <|> pointed.map fun (x, e, s) => ([(x, e)], s) with
  | none => bindTarget prog env s
  | some (bound, s) =>
    let env := bound.foldl (init := env) fun env (x, e) => env.push x ((inferExpr prog env .unknown e).2.getD .unknown)
    let (bindings, store, after) := (bindTarget prog env s).getD ([], s, id)
    let saves := bound.map fun (x, e) => match e with
      -- The view that a call returns lies in no place, and is held in a variable.
      | .place (.deref _ made) => .decl x .unknown (some made)
      | e => if x.startsWith "$ref" then .refDecl x e else .decl x .unknown (some e)
    some (saves ++ bindings, store, after)

/-- Resolve a destination in its own scope, then expand a write into a
read, late through a setter (`lateStore`), and a write. Each saved index
sees the preceding bindings. -/
def bindTargets (prog : Program) (result : Ty) (env : TyEnv) (s : Stmt) : Option (List Stmt × TyEnv) := do
  let (bindings, store, late) ← bindPointed prog env s
  let (rev, final) := (bindings ++ [store]).foldl (init := ([], env)) fun (ss, scope) st =>
    let (st', scope') := inferSimpleStmt prog result scope st
    (st' :: ss, scope')
  return ((rev.modifyHead late).reverse, final)

/-- `bindTargets`, with the value saved right before the write, after the
destination, where it is one that `savedValue` tells. -/
def bindWrites (prog : Program) (result : Ty) (env : TyEnv) (s : Stmt) : Option (List Stmt × TyEnv) :=
  match savedValue prog env s with
  | none => bindTargets prog result env s
  | some (value, s) =>
    let (value, env) := inferSimpleStmt prog result env value
    (bindTargets prog result env s).map fun (ss, final) => (ss.dropLast ++ value :: ss.getLast?.toList, final)

/-- `inferUnpack`, or what the write `s` to a slice stands for
(`sliceWrite`), or `bindWrites`, when `s` is one of these; `kept` as in
`BodyScope`. -/
def inferWrites (prog : Program) (result : Ty) (env : TyEnv) (s : Stmt) (rest : List Stmt) (kept : Bool) :
    Option (List Stmt × TyEnv) :=
  inferUnpack prog result env s rest kept <|>
  match sliceWrite prog env (inferExpr prog env .unknown) s with
  | some s => bindWrites prog result env s <|>
    let (s', env') := inferSimpleStmt prog result env s
    some ([s'], env')
  | none => bindWrites prog result env s

/-- The returned `e`, but the place itself for a view that `inferExpr` reads as
a plain one and makes one again whose type names its origin: the function may
give a reference to that place (#1822). -/
def returnedHeld : Expr → Expr
  | .method (.deref v (.method p shown [])) held [] =>
    if shown == heldShown && makesHeld held then .place p else .method (.deref v (.method p shown [])) held []
  | e => e

/-- The statements that `return e` is. In a function whose `out` parameter
is the result, it initializes that parameter with `e`, which the model reads
as the assignment to it and then a bare `return`; a `return` of its bare
source name is left for validation to reject, even if a declaration in that
block shadows it. -/
def BodyScope.returned (sc : BodyScope) (env : TyEnv) (e : Expr) : List Stmt :=
  let e' := standing sc.prog sc.result e (returnedHeld (inferExpr sc.prog env sc.result e).1)
  match sc.out with
  | some r =>
    let namesOut := match e with
      | .place (.var x) => bindsSourceName r x
      | _ => false
    if namesOut then [.ret (some e')] else [.assign (.var r) e', .ret none]
  | none => [.ret (some e')]

/-- Infers the statement `s` with `simple`, or the statements that it stands for: those
that find a moved value or read an element first. -/
def BodyScope.inferAlone (sc : BodyScope) (env : TyEnv) (simple : TyEnv → Stmt → List Stmt × TyEnv)
    (s : Stmt) : List Stmt × TyEnv :=
  let named := match s with
    | .expr (.place p) => namedPlace? sc.prog env p
    | _ => none
  match named, movedLines? sc.prog env env.vars.length s with
  | some ss, _ => (ss.flatMap fun s => (simple env s).1, env)
  | none, some ss => ss.foldl (init := ([], env)) fun (done, env) s =>
    let (s', env) := simple env s
    (done ++ s', env)
  | none, none =>
    if let some (read, store) := env.readElement s then
      let (first, env) := simple env read
      let (last, env) := simple env store
      (first ++ last, env)
    else simple env s

/-- Infers the statement `s`, which holds no block, before the statements
`rest` of its block: the statements that it stands for, and the types in
scope after them. A target that finds no place, or finds it late, comes first
(`TyEnv.wrongTarget?`). -/
def BodyScope.inferLine (sc : BodyScope) (env : TyEnv) (s : Stmt) (rest : List Stmt) :
    List Stmt × TyEnv :=
  match s with
  | .ret (some e) => (sc.returned env e, env)
  -- A bare `return` gives the one value of `NoneType` (#1907).
  | .ret none => (if sc.out.isNone && sc.result == noneTy then sc.returned env (.place (.var "None")) else [s], env)
  | s =>
    if let some ss := env.wrongTarget? sc.prog s rest then
      ss.foldl (init := ([], env)) fun (done, env) s =>
        let (s', env) := inferSimpleStmt sc.prog sc.result env s
        (done ++ [s'], env)
    else
    if let some r := env.testLength sc.prog sc.result s then r else
    let (before, after) := placesAround s rest
    let starts := !(chainPlaces (s :: rest)).isEmpty
    let s := env.takeElement sc.prog (chainLine sc.prog env (env.linkedLine s))
    let simple (env : TyEnv) (s : Stmt) :=
      match inferWrites sc.prog sc.result env s rest sc.kept with
      | some r => r
      | none => let (s', env') := inferSimpleStmt sc.prog sc.result env s; ([s'], env')
    let each (env : TyEnv) (ss : List Stmt) := ss.foldl (init := ([], env)) fun (done, env) s =>
      let (s', env) := simple env s
      (done ++ s', env)
    let (first, env) := each env (env.linkLines sc.prog before)
    let (own, env) := match if starts then env.firstStore? s else none with
      | some s => simple env s
      | none => sc.inferAlone env simple s
    let (last, env) := each env (env.linkLines sc.prog after)
    (first ++ own ++ last, env)

end MojoGrimoire.Parse
