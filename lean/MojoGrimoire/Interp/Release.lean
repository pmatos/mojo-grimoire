import MojoGrimoire.Interp.Machine

/-!
The releases around an operation that is no call.

An expression that is no call or method call may hold a group of places that
die once its operands are read, before it runs, a second that dies once it
is done, and a third that dies after the temporaries it borrows end. A copy
runs the first group before it reads its source, and the other two after;
every other expression reads itself first and then runs all three, which is
why the releases are separate from `MojoGrimoire.Interp.Eval`.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The expression `e` with the releases `pre`, `early` and `post` around it,
evaluated by `eval`, whose places `drop` destroys. A copy runs `pre` before
it reads its source. -/
def evalReleased (eval : Expr → EvalM Value) (drop : List Place → EvalM Unit)
    (e : Expr) (pre early post : List Place) : EvalM Result := do
  if e matches .copy .. then drop pre
  let v ← eval e
  drop (if e matches .copy .. then early ++ post else pre ++ early ++ post)
  pure (.value v)

end MojoGrimoire.Interp
