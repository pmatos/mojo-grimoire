import MojoGrimoire.Interp.Run
import MojoGrimoire.Check.Elaboration
import MojoGrimoireProofs.Check.ListPassing
import MojoGrimoire.Parse.Infer

/-! Exclusivity of whole lists and of elements passed mutably. -/

namespace MojoGrimoireTest.Check.ListPassing

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The list may not be passed after its mutable element, even across a
copied argument. Neither the index nor the type of the elements matters. -/
example {prog : Program} {s out : State} {x f : Name} {v : VarState} {u t : Ty} {i : Expr}
    {sig : Signature} (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp)
    (callee : callSig prog f = .ok sig)
    (params : sig.params = [⟨.mutable, "a", u⟩, ⟨.read, "b", .int⟩, ⟨.read, "c", .list u⟩]) :
    (checkExprAs prog false (.call f [.place (.index (.var x) i), .int 3, .place (.var x)])).run s ≠
      .ok (t, out) := by
  intro ok
  have apart := checkExprAs_listArgumentsApart callee ok
  rw [params] at apart
  rw [List.zip_cons_cons, List.pairwise_cons] at apart
  have bad := apart.1 (.place (.var x), ⟨.read, "c", .list u⟩) (by simp) x
    (.element found list plain) (.root found list plain (.inl rfl))
  cases bad.1

end MojoGrimoireTest.Check.ListPassing
