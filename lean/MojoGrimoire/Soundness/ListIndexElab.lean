import MojoGrimoire.Elab.OperationTransfers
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

/-- With no owned slots to destroy, elaborating an element of a place keeps
it, and destroys nothing at it, when elaboration keeps the place and the
index, which makes no temporary. -/
theorem elabPlace_index (ctx : Ctx) (owned : ctx.owned = []) {p : Place} {i : Expr}
    (base : ∀ after, (elabPlace ctx p after false).1 = p) (temps : tempsIn i = [])
    (index : ∀ after, (elabExpr { ctx with owned := [], indexOwned := true } true i after).out = i)
    (after : List Place) (defer : Bool) :
    elabPlace ctx (.index p i) after defer = (.index p i, []) := by
  simp [Elab.elabPlace_index, indexExpr, indexEarly, withDropsOf, owned, temps, MojoGrimoire.Check.union, index, diff,
    base, outerOnly]

end MojoGrimoire.Soundness
