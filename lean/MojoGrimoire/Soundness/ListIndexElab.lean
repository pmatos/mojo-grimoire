import MojoGrimoire.Elab.Elaborate

/-!
Elaboration keeps an element `xs[i]` of a variable when it keeps the index
`i`. Naming temporaries reaches the index alone. In a function that owns no
slot to destroy, an index that makes no temporary is elaborated with
nothing to destroy, so no drop is placed in it.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Elab

/-- Naming temporaries keeps an element of a variable when it keeps its index. -/
theorem tempPlace_elem {prog : Program} {env : TyEnv} {acc : Temps} {i : Expr} (x : Name)
    (index : tempExpr prog env acc i = (i, acc)) :
    tempPlace prog env acc (.index (.var x) i) = (.index (.var x) i, acc) := by
  simp [tempPlace, index]

/-- With no owned slots to destroy, elaborating an element of a variable
keeps it, and destroys nothing at it, when elaboration keeps its index,
which makes no temporary. -/
theorem elabPlace_elem (ctx : Ctx) (owned : ctx.owned = []) (x : Name) {i : Expr} (temps : tempsIn i = [])
    (index : ∀ after, (elabExpr ctx true i after).out = i) (after : List Place) (defer : Bool) :
    elabPlace ctx (.index (.var x) i) after defer = (.index (.var x) i, []) := by
  have same : { ctx with owned := [] } = ctx := by rw [← owned]
  simp [elabPlace, owned, temps, MojoGrimoire.Check.union, same, index, diff]

end MojoGrimoire.Soundness
