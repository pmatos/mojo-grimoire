import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Check.PointerReads
import MojoGrimoireProofs.Soundness.CheckFunctions

/-!
Entry facts for an explicit initializer in an accepted program. The
initializer selected for construction has distinct parameter names and
a validated block from its actual parameter frame. Where it falls through,
the resulting state satisfies the exit tests used by the receiver proof.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check

/-- The shape of an accepted initializer: it returns nothing. -/
theorem initShape {name : Name} {fd : FunDecl} (ok : checkInitShape name fd = .ok ()) :
    fd.result = .noneType ∧ fd.origin = none := by
  unfold checkInitShape at ok
  obtain ⟨⟨⟩, receiver, -⟩ := except_bind ok
  unfold initReceiver at receiver
  obtain ⟨⟨⟩, -, receiver⟩ := except_bind receiver
  dsimp only at receiver
  split at receiver
  · split at receiver
    · split at receiver
      · next shape =>
        obtain ⟨result, origin⟩ := Bool.and_eq_true_iff.mp shape
        exact ⟨eq_of_beq result, Option.isNone_iff_eq_none.mp origin⟩
      · cases receiver
    · cases receiver
  · cases receiver

/-- A successful flow pass of an initializer includes its signature,
the block from its parameter state and, on ordinary fallthrough, the
exit tests. -/
theorem checkInit_block {prog : Program} {s : Name} {fd : FunDecl} {r : BodyResult}
    (available : isUnavailable prog (methodCallee s fd.name) = false)
    (params : ∀ p ∈ fd.params, holdsPointer p.ty = false) (ok : checkInit prog false .flow .ends s fd = .ok r) :
    checkSignature prog fd (isAppliedName s) = .ok () ∧ fd.result = .noneType ∧ fd.origin = none ∧
    ∃ st, (checkBlock prog fd fd.body).run (funStart prog fd .flow) = .ok ((), st) ∧
      (st.live = true → exitOutside fd.body = none → ∃ last, (checkExit prog).run st = .ok ((), last)) := by
  unfold checkInit at ok
  obtain ⟨⟨⟩, shape, ok⟩ := except_bind ok
  obtain ⟨result, origin⟩ := initShape shape
  unfold checkBody at ok
  obtain ⟨⟨⟩, signature, ok⟩ := except_bind ok
  obtain ⟨_, _, ok⟩ := except_bind ok
  simp only [available, Bool.false_eq_true, ite_false] at ok
  obtain ⟨⟨missing, last⟩, body, ok⟩ := except_bind ok
  obtain ⟨⟨⟩, st, block, body⟩ := CallInput.bind_success body
  rw [Check.openStates_plain prog params, List.append_nil] at block
  refine ⟨signature, result, origin, st, block, fun live quiet => ?_⟩
  rw [quiet] at body
  obtain ⟨_, _, got, body⟩ := CallInput.bind_success body
  cases got
  simp only [live, result, origin, bne_self_eq_false, Option.isSome_none, Bool.or_self, Bool.not_true,
    Bool.false_eq_true, ite_false] at body
  obtain ⟨⟨⟩, last, exit, _⟩ := CallInput.bind_success body
  exact ⟨last, exit⟩

/-- The selected initializer passes lifetime validation from its parameters
through any ordinary fallthrough. The parameter names include the receiver
when the first parameter is `out self`. -/
theorem accepted_initializer_block {prog : Program} {sd : StructDecl} {fd : FunDecl} (plain : PlainStructs prog)
    (accepted : checkProgram prog = .ok ()) (found : Check.Declares prog sd.name sd)
    (init : sd.init = some fd) (params : ∀ p ∈ fd.params, holdsPointer p.ty = false) :
    (fd.params.map Param.name).Nodup ∧
    fd.result = .noneType ∧ fd.origin = none ∧
    ∃ st, (checkBlock prog fd fd.body).run (funStart prog fd .flow) = .ok ((), st) ∧
      (st.live = true → exitOutside fd.body = none →
        ∃ last, (checkExit prog).run st = .ok ((), last)) := by
  obtain ⟨missing, abandoned, _, flow⟩ := accepted_phases plain accepted
  obtain ⟨⟨_, checked⟩, -⟩ := ((ValidationPreservation.flow_iff prog false missing abandoned).mp flow).2.1 _
    (initializer_action found.mem init)
  obtain ⟨signature, block⟩ := checkInit_block (plain.availableInit sd found.mem fd init) params checked
  exact ⟨EntryPreservation.signature_distinct prog fd signature, block⟩

end MojoGrimoire.Soundness
