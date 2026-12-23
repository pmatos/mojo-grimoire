import MojoGrimoireProofs.Soundness.ScalarFunctions

/-! Two initializers share a prefix and pass an initialized field alongside
a mutable argument. One executes the call in a loop and branches on
the accumulated result. A third joins two writes to a missing field.
The remaining cases exercise early returns inside the arms and loops. -/

namespace MojoGrimoireTest.Soundness.InitializerEffects

open MojoGrimoire.Elab MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def x : Param := ⟨.mutable, "x", .int⟩

private def first : Place := .field (.var "self") "first"
private def last : Place := .field (.var "self") "last"
private def next : Expr := .call "bump" [.place (.var "x")]
private def combine : Expr :=
  .call "mix" [.place first, next, .binary .add (.place first) (.int 1)]
private def accumulate : Expr := .call "mix" [.place first, next, .place last]

private theorem ordinary {prog : Program} :
    ∀ p ∈ [x], (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false := by
  intro p mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨.inl rfl, by rw [isTempName, String.startsWith_string_eq_false_iff]; decide⟩

end MojoGrimoireTest.Soundness.InitializerEffects
