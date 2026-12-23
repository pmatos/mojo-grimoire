import MojoGrimoire.Check.Ownership
import MojoGrimoire.Elab.Source

/-!
The input to lifetime elaboration may already contain generated temporary
fills. This module identifies the slots named by those fills or by explicit
destructions, including ones nested in subscript operands. Original source
syntax names none. Naming temporaries introduces only generated cell names.
-/

namespace MojoGrimoire.Check.ExpressionLiveness

open MojoGrimoire.Core MojoGrimoire.Elab

theorem sourcePlace_ne_tempName (q : Place) (ordinary : q.sourceSyntax = true) (k : Nat) : q ≠ .var (tempName k) := by
  intro h
  subst q
  simp [Place.sourceSyntax, isTempName_tempName] at ordinary

end MojoGrimoire.Check.ExpressionLiveness
