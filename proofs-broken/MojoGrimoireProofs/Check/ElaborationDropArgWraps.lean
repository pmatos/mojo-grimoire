import MojoGrimoireProofs.Check.ElaborationDropIndexStep
import MojoGrimoire.Check.Ownership

/-!
The argument wrappings of the typing steps: an argument that the explicit
form wrapped in its inner literal's releases is checked as the literal
(`MojoGrimoire.Check.argChecked`). Reading an argument as that literal
keeps every wrapping of the source, and releases no place that the
argument did not release, so a step that tracks a wrapped operand tracks
the argument the checker reads.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab

/-- A place that a literal's own releases release is released by the wrapper. -/
theorem mem_releasesIn_literalArg {e : Expr} {q : Place}
    (m : q ∈ releasesIn (literalArg e)) : q ∈ releasesIn e := by
  cases e with
  | withDrops inner pre early post =>
    cases inner with
    | list t es =>
      simp only [literalArg, releasesIn] at m ⊢
      simp_all [List.mem_append]
    | _ => simpa [literalArg] using m
  | _ => simpa [literalArg] using m

/-- Checking an argument as its inner literal releases no place it did not. -/
theorem mem_releasesIn_argChecked {load : ArgLoad} {e : Expr} {q : Place}
    (m : q ∈ releasesIn (argChecked load e)) : q ∈ releasesIn e := by
  cases load with
  | operand => simpa [argChecked] using m
  | call => exact mem_releasesIn_literalArg m
  | value => exact mem_releasesIn_literalArg m

/-- Checking an argument as its inner literal keeps its wrapping. -/
theorem wraps_argChecked (load : ArgLoad) {e e' : Expr} (w : Wraps e e') :
    Wraps (argChecked load e) (argChecked load e') := by
  cases load with
  | operand => exact w
  | call => exact wraps_literalArg w
  | value => exact wraps_literalArg w


end MojoGrimoire.Check.TypeCleanup
