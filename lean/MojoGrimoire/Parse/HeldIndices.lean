import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Parse.RunsCall

/-!
The index of an augmented assignment that a getter takes by `ref` (#1582).

In `s[t[k]] += v`, where the getter of `s` takes its index by value, the getter of `t` runs
once for the getter of `s` and once for its setter. Where it takes the index by `ref`, the
reference needs a place, so what the getter of `t` gives is kept in a hidden variable, and
that getter runs once.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The subscript `p` with its index in the hidden variable that ends in `key`, and its declaration,
when `p` is read `late` and the getter of `p` takes the index by `ref` and another getter gives it, or gives the only
element of the list that it is. -/
def heldForRef? (prog : Program) (env : TyEnv) (late : Bool) (key : Name) : Place → Option (List Stmt × Place)
  | .index q i => do
    let (_, fd) ← declaredMethod prog (env.placeTy prog q) (getterOf i)
    let prm ← otherParam fd
    guard (late && prm.conv == .ref && !severalIndices i && !placeRunsCall (inferPlace prog env q).place)
    let given ← match prm.ty, i with
      | .list t, .list .unknown [e] => some (inferExpr prog env t e).1
      | .list _, _ => none
      | t, i => some (inferExpr prog env t i).1
    guard (getterCall prog given)
    let x := "$index" ++ key
    pure ([.decl x prm.ty (some i)], .index q (.place (.var x)))
  | _ => none

end MojoGrimoire.Parse
