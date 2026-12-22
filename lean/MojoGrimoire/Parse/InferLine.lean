import MojoGrimoire.Parse.InferUnpack

/-!
Type inference for one statement that holds no block, where it stands in
its block: a statement of a pattern stands for several (`inferUnpack`), a
write saves what its place evaluates (`bindTargets`), and a `return` in a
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

/-- Resolve a destination in its own scope, then expand a write into a
read, late through a setter (`lateStore`), and a write. Each saved index
sees the preceding bindings. -/
def bindTargets (prog : Program) (result : Ty) (env : TyEnv) (s : Stmt) : Option (List Stmt × TyEnv) := do
  let (bindings, store, late) ← bindTarget prog env s
  let (rev, final) := (bindings ++ [store]).foldl (init := ([], env)) fun (ss, scope) st =>
    let (st', scope') := inferSimpleStmt prog result scope st
    (st' :: ss, scope')
  return ((rev.modifyHead late).reverse, final)

/-- The statements that `return e` is. In a function whose `out` parameter
is the result, it initializes that parameter with `e`, which the model reads
as the assignment to it and then a bare `return`; a `return` of its bare
source name is left for validation to reject, even if a declaration in that
block shadows it. -/
def BodyScope.returned (sc : BodyScope) (env : TyEnv) (e : Expr) : List Stmt :=
  let e' := standing sc.prog sc.result e (inferExpr sc.prog env sc.result e).1
  match sc.out with
  | some r =>
    let namesOut := match e with
      | .place (.var x) => bindsSourceName r x
      | _ => false
    if namesOut then [.ret (some e')] else [.assign (.var r) e', .ret none]
  | none => [.ret (some e')]

/-- Infers the statement `s`, which holds no block, before the statements
`rest` of its block: the statements that it stands for, and the types in
scope after them. -/
def BodyScope.inferLine (sc : BodyScope) (env : TyEnv) (s : Stmt) (rest : List Stmt) :
    List Stmt × TyEnv :=
  match s with
  | .ret (some e) => (sc.returned env e, env)
  | s =>
    match inferUnpack sc.prog sc.result env s rest <|> bindTargets sc.prog sc.result env s with
    | some r => r
    | none => let (s', env') := inferSimpleStmt sc.prog sc.result env s; ([s'], env')

end MojoGrimoire.Parse
