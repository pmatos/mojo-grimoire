import MojoGrimoireProofs.Soundness.ScalarFunctions

/-!
The recursive Box initializer in the source test in InitializerCall.
Exercise both replacement orders and the same independent argument with
an empty and a whole receiver. Ordinary functions are unused here.
-/

namespace MojoGrimoireTest.Soundness.InitializerRecursion
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Soundness

private def n : Param := ⟨.read, "n", .int⟩
private def arg : Expr := .place (.var "n")
private def next : Expr := .binary .add arg (.int 1)
private def first : Place := .field (.var "self") "n"
private def last : Place := .field (.var "self") "m"

private def branch (k : Int) (e : Expr) : Stmt :=
  .ifElse (.binary .eq arg (.int k)) [.ret (some (.call "Box" [e]))] []
#guard !aliasesSelf [] (.call "Box" [next]) && aliasesSelf [] (.call "Box" [.place last])

private theorem ordinary {prog : Program} :
    ∀ p ∈ [n], (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false := by
  intro p mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨.inl rfl, by rw [isTempName, String.startsWith_string_eq_false_iff]; decide⟩

end MojoGrimoireTest.Soundness.InitializerRecursion
