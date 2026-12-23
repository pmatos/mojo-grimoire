import MojoGrimoire.Elab.Temps

/-!
Elaboration keeps an element `p[i]` of a place when it keeps the place and
the index `i`. In a function that owns no slot to destroy, an index that makes no
temporary is elaborated with nothing to destroy, so no drop is placed in
it.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Elab

/-- Naming temporaries keeps an element of a place when it keeps the place
and the index. -/
theorem tempPlace_index {prog : Program} {env : TyEnv} {acc : Temps} {p : Place} {i : Expr}
    (base : tempPlace prog env acc p = (p, acc)) (index : tempExpr prog env acc i = (i, acc)) :
    tempPlace prog env acc (.index p i) = (.index p i, acc) := by
  simp [tempPlace, base, index]

end MojoGrimoire.Soundness
