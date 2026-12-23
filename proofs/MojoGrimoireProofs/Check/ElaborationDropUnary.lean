import MojoGrimoireProofs.Check.ElaborationDropOperand

/-!
The step of `TypeCleanup.DropBelow` for a unary operation, which the second
pass may wrap in releases. Releases around an operation that is neither a
call nor a binary operation run after it, the ones before it included, and
in a quiet state outside instantiation they keep the shape when the places
are destructible (`end_target`), and a failure of the operation is a
failure of the wrapped one. Inside, the operation's misfit comes from its
operand's form (`tracks_operandTy`), and a wrapped operand is a `__bool__`
test exactly where the source operand is one, so the check
of the test's result agrees with the source's, a rejection included.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem rejectAfter_fails {α : Type} (typing : CheckM Unit) (err : CheckError) (s : State) :
    ∃ e, (rejectAfter typing err : CheckM α).run s = .error e := by
  unfold rejectAfter
  cases ht : (inTypePhase typing).run s with
  | error e => exact ⟨e,by rw [StateT.run_bind,ht]; rfl⟩
  | ok pair => exact ⟨err,by rw [bind_value ht]; rfl⟩

theorem methodUnary_wraps (p : Program) (op : UnOp) {a a' : Expr} (_w : Wraps a a') (ta : Ty) :
    methodUnaryTy p op a' ta = methodUnaryTy p op a ta := rfl

end MojoGrimoire.Check.TypeCleanup
