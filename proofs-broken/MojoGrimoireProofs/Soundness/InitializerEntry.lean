import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Soundness.CheckFunctions

/-!
Entry facts for an explicit initializer in an accepted program. The
initializer selected for construction has distinct parameter names and
a validated block from its actual parameter frame. Where it falls through,
the resulting state satisfies the exit tests used by the receiver proof.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check

/-- The selected initializer passes lifetime validation from its parameters
through any ordinary fallthrough. The parameter names include the receiver
when the first parameter is `out self`. -/
theorem accepted_initializer_block {prog : Program} {sd : StructDecl} {fd : FunDecl}
    (accepted : checkProgram prog = .ok ()) (found : findStruct prog sd.name = some sd)
    (init : sd.init = some fd) :
    (fd.params.map Param.name).Nodup ∧
    fd.result = .noneType ∧ fd.origin = none ∧
    ∃ st, (checkBlock prog fd fd.body).run (funStart prog fd .flow) = .ok ((), st) ∧
      (st.live = true → exitOutside fd.body = none →
        ∃ last, (checkExit prog).run st = .ok ((), last)) := by
  obtain ⟨_, checked⟩ := TempPrefixPreservation.accepted_actions accepted _
    (initializer_action (findStruct_some found).1 init)
  obtain ⟨signature, block⟩ := checkInit_block checked
  exact ⟨EntryPreservation.signature_distinct prog fd signature, block⟩

end MojoGrimoire.Soundness
