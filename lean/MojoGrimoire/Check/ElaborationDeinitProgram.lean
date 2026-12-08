import MojoGrimoire.Check.ElaborationManagedProgram
import MojoGrimoire.Check.ElaborationDeinitBody
import MojoGrimoire.Check.ElaborationReceiverAccepted

/-!
Direct checking of a source program whose structs may declare an explicit
destructor of `pass` statements. Elaboration drops each field of `self`
that needs a drop before such a body, as a slot of its own. Functions and
methods are the pass-only bodies of `ManagedProgramPreservation`, and
initializers stay implicit. All three tiers validate the generated
program itself.
-/

namespace MojoGrimoire.Check.ReceiverPreservation

open MojoGrimoire.Core MojoGrimoire.Elab
open ValidationPreservation FunctionExitPreservation PassBodyPreservation ManagedProgramPreservation

/-- Pass-only functions and methods, implicit initializers, and destructors
that are implicit or consist of `pass` statements. -/
structure DeinitPassProgram (p : Program) : Prop where
  free : ∀ fd ∈ p.funs, PassFunction fd
  methods : ∀ sd ∈ p.structs, ∀ fd ∈ sd.methods, PassFunction fd
  implicitInit : ∀ sd ∈ p.structs, sd.init = none
  deinits : ∀ sd ∈ p.structs, ∀ b, sd.deinit = some b → ∃ n, b = passes n

theorem deinit_selection (p : Program) (h : DeinitPassProgram p) (accepted : checkProgram p = .ok ()) (strict : Bool)
    (R : BodyCheck → BodyCheck → Prop) (carry : ∀ a b, EqualBodies a b → R a b) : Bodies p strict R where
  funs i fd mem := carry _ _ (by
    obtain ⟨⟨n,body⟩, origin, ordinary⟩ := h.free fd (List.mem_of_getElem? mem)
    intro ph st phase
    have fn : checkFunctionName (elabFun p fd) = checkFunctionName fd := rfl
    have conv : checkConventions (elabFun p fd).name (elabFun p fd).params = checkConventions fd.name fd.params := rfl
    simp only [checkFun,fn,conv,pass_body_eq p fd strict ph st false (some none) n body ordinary origin phase])
  inits i sd hs fd mem := by rw [h.implicitInit sd (List.mem_of_getElem? hs)] at mem; cases mem
  methods i sd hs j fd mem := carry _ _ (by
    obtain ⟨⟨n,body⟩, origin, ordinary⟩ := h.methods sd (List.mem_of_getElem? hs) fd (List.mem_of_getElem? mem)
    intro ph st phase
    have op : operatorMisfit (elabFun p fd) = operatorMisfit fd := rfl
    have shape : checkMethodShape sd.name (elabFun p fd) = checkMethodShape sd.name fd := rfl
    simp only [checkMethod,op,shape,pass_body_eq p fd strict ph st false (some (some sd.name)) n body ordinary origin phase])
  deinits i sd hs b mem := carry _ _ (by
    obtain ⟨n, rfl⟩ := h.deinits sd (List.mem_of_getElem? hs) b mem
    obtain ⟨found, distinct⟩ := accepted_struct accepted i sd hs
    intro ph st phase
    exact deinit_pass_eq p sd found distinct n strict ph st false none phase)

theorem deinit_fold_bodies (p : Program) (h : DeinitPassProgram p) (accepted : checkProgram p = .ok ()) (a b : FunDecl)
    (pair : LoweredBody p a b) :
    checkBody (elabProgram p) false .type .ends b true = checkBody p false .type .ends a true := by
  cases pair with
  | function i fd mem =>
    obtain ⟨⟨n,body⟩,origin,ordinary⟩ := h.free _ (List.mem_of_getElem? mem)
    exact pass_body_eq p _ false .type .ends true none n body ordinary origin (by intro eq; cases eq)
  | init i sd hs fd mem => rw [h.implicitInit sd (List.mem_of_getElem? hs)] at mem; cases mem
  | method i sd hs j fd mem =>
    obtain ⟨⟨n,body⟩,origin,ordinary⟩ := h.methods sd (List.mem_of_getElem? hs) _ (List.mem_of_getElem? mem)
    exact pass_body_eq p _ false .type .ends true none n body ordinary origin (by intro eq; cases eq)
  | deinit i sd hs body mem =>
    obtain ⟨n, rfl⟩ := h.deinits sd (List.mem_of_getElem? hs) body mem
    obtain ⟨found, distinct⟩ := accepted_struct accepted i sd hs
    exact deinit_pass_eq p sd found distinct n false .type .ends true none (by intro eq; cases eq)

theorem checkElaborated_deinitPassProgram (s : SourceProgram) (fragment : DeinitPassProgram s.core)
    (accepted : checkProgram s.core = .ok ()) : checkElaborated (elaborateSource s) = .ok () := by
  apply checkElaborated_of_bodies s (programFolds_elabProgram _) (indexedCalls_elabProgram _) _ _ _ accepted
  · intro strict _
    apply deinit_selection _ fragment accepted strict
    intro a b same r events ok
    exact ⟨events, (same .type .ends (by intro eq; cases eq)).trans ok⟩
  · intro strict _
    apply deinit_selection _ fragment accepted strict
    intro a b same ok
    rw [show b .flow .ends = a .flow .ends from same .flow .ends (by intro eq; cases eq)]
    exact ok
  · intro _ a b pair ok
    rw [deinit_fold_bodies s.core fragment accepted a b pair]
    exact ok

/-- Recheck exactly the explicit program that the source entry returns,
when its destructors are implicit or consist of `pass` statements. -/
theorem checkedSource_rechecks_deinits (s : SourceProgram) (fragment : DeinitPassProgram s.core) (ir : ElaboratedProgram)
    (accepted : checkSource s = .ok ir) : checkElaborated ir = .ok () := by
  rw [checkSource_eq] at accepted
  cases verdict : checkProgram s.core with
  | error err => rw [verdict] at accepted; cases accepted
  | ok uv =>
    rw [verdict] at accepted
    cases accepted
    exact checkElaborated_deinitPassProgram s fragment verdict

end MojoGrimoire.Check.ReceiverPreservation
