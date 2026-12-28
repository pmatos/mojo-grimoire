import MojoGrimoire.Check.State

/-!
The union of two lists when one of them is empty, which is the other. Most
operands of a call add no slot to those that live after it, and to copy a
long list for each of them takes time that grows with the depth of a nest of
calls (#305). The theorem lets the compiled code use `quickUnion` in place of
`union`.
-/

namespace MojoGrimoire.Check

/-- `union`, which gives back a list that the other adds nothing to. -/
def quickUnion {α : Type} [BEq α] (a b : List α) : List α :=
  match a, b with
  | a, [] => a
  | [], b => b
  | a, b => a ++ b.filter (!a.contains ·)

@[csimp] theorem union_eq_quickUnion : @union = @quickUnion := by
  funext α _ a b
  unfold union quickUnion
  split
  · simp
  · simp
  · rfl

end MojoGrimoire.Check
