import MojoGrimoireProofs.Soundness.ScalarLocals

/-!
Returning from a scalar function destroys its owned locals and `var`
parameters, including conditionally initialized ones, skips its `read`
and `mut` parameters, whose cells keep complete values of their types, and
its references bound with `ref`, which it does not own, and changes no
other cell. Clearing a visited cell preserves the
fact that each remaining location contains a blank or a complete value
of a local, a scalar or a list of scalars.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- Bindings in the same cell, neither a reference bound with `ref`, agree
on whether the function owns it. -/
def Owners (env : Env) : Prop :=
  ∀ a ∈ env, ∀ b ∈ env, a.2.alias = false → b.2.alias = false → a.2.ref.loc = b.2.ref.loc →
    a.2.owned = b.2.owned

/-- The blank of either complete scalar is the uninitialized slot. -/
theorem ScalarValue.blank {t v} (h : ScalarValue t v) : v.blank = .uninit := by cases h <;> rfl

end MojoGrimoire.Soundness
