import MojoGrimoire.Parse.WriteTargets

/-!
The values of the targets of a chain of assignments that only their types
tell (#1600).

In `a = xs[0] = 5` the value of `xs[0] = 5` is the element, where the
container gives a reference to it, and `None` where a `__setitem__` stores it,
as in a dictionary. `x: T` with no value asks that `x` can change, and does
nothing else. The parser writes both as calls that no program can name. A
function of the prelude named alone, as in `print`, does nothing.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The value `e`, with what an assigned element gives in the place of the
call that asks for it. -/
def chainValue (prog : Program) (env : TyEnv) : Expr → Expr
  | .call "$stored" [.place p] => if setsSubscript prog env p then .place (.var "None") else .place p
  | e => e

/-- The statement `s` of a chain once the types in scope are known. A place
that cannot change is assigned to itself, which is an error. -/
def chainLine (prog : Program) (env : TyEnv) : Stmt → Stmt
  | .decl x t (some e) => .decl x t (some (chainValue prog env e))
  | .assign p e => .assign p (chainValue prog env e)
  | .discard e => .discard (chainValue prog env e)
  | .expr (.call "$mutable" [.place p]) =>
    if !env.mutableAt prog (.place p) then .assign p (.place p)
    else if p matches .var _ then .discard (.place (.var "None"))
    else if getterSubscript prog env p then .refDecl "$place" (.place p)
    else .expr (.place p)
  | .expr (.place (.var x)) =>
    if (env.lookup x).isNone && Check.preludeFunctions.contains x && !prog.funs.any (·.name == x) then
      .discard (.place (.var "None")) else .expr (.place (.var x))
  | .expr (.call f [p, e]) => .expr (.call f [p, chainValue prog env e])
  | s => s

end MojoGrimoire.Parse
