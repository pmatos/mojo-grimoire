import MojoGrimoire.Check.ElaborationValidation
import MojoGrimoire.Check.ElaborationPassBody
import MojoGrimoire.Check.ElaborationFold
import MojoGrimoire.Check.ElaborationIndex

/-!
Direct checking of a source program with any number of managed parameter
destructions. The program can contain arbitrary struct field types, multiple
methods and functions, and nontrivial declaration metadata. Each ordinary
function or method body contains zero or more `pass` statements. Structs
use their implicit initializers and destructors. All three executable tiers
validate the generated program itself.
-/

namespace MojoGrimoire.Check.ManagedProgramPreservation

open MojoGrimoire.Core MojoGrimoire.Elab
open ValidationPreservation FunctionExitPreservation PassBodyPreservation

structure PassFunction (fd : FunDecl) : Prop where
  body : ∃ n, fd.body = passes n
  value : fd.origin = none
  ordinary : ∀ a ∈ fd.params, a.conv ≠ .out

structure PassProgram (p : Program) : Prop where
  free : ∀ fd ∈ p.funs, PassFunction fd
  methods : ∀ sd ∈ p.structs, ∀ fd ∈ sd.methods, PassFunction fd
  implicitInit : ∀ sd ∈ p.structs, sd.init = none
  implicitDeinit : ∀ sd ∈ p.structs, sd.deinit = none

abbrev EqualBodies (a b : BodyCheck) := ∀ ph st, ph ≠ .inst → b ph st = a ph st

theorem selection (p : Program) (h : PassProgram p) (strict : Bool) (R : BodyCheck → BodyCheck → Prop)
    (carry : ∀ a b, EqualBodies a b → R a b) : Bodies p strict R where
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
  deinits i sd hs b mem := by rw [h.implicitDeinit sd (List.mem_of_getElem? hs)] at mem; cases mem

theorem fold_bodies (p : Program) (h : PassProgram p) (a b : FunDecl) (pair : LoweredBody p a b) :
  checkBody (elabProgram p) false .type .ends b true = checkBody p false .type .ends a true := by
  cases pair with
  | function i fd mem =>
    obtain ⟨⟨n,body⟩,origin,ordinary⟩ := h.free _ (List.mem_of_getElem? mem)
    exact pass_body_eq p _ false .type .ends true none n body ordinary origin (by intro eq; cases eq)
  | init i sd hs fd mem => rw [h.implicitInit sd (List.mem_of_getElem? hs)] at mem; cases mem
  | method i sd hs j fd mem =>
    obtain ⟨⟨n,body⟩,origin,ordinary⟩ := h.methods sd (List.mem_of_getElem? hs) _ (List.mem_of_getElem? mem)
    exact pass_body_eq p _ false .type .ends true none n body ordinary origin (by intro eq; cases eq)
  | deinit i sd hs body mem => rw [h.implicitDeinit sd (List.mem_of_getElem? hs)] at mem; cases mem

theorem checkElaborated_passProgram (s : SourceProgram) (fragment : PassProgram s.core) (accepted : checkProgram s.core = .ok ()) :
    checkElaborated (elaborateSource s) = .ok () := by
  apply checkElaborated_of_bodies s (programFolds_elabProgram _) (indexedCalls_elabProgram _) _ _ _ accepted
  · intro strict _
    apply selection _ fragment strict
    intro a b same r events ok
    exact ⟨events, (same .type .ends (by intro eq; cases eq)).trans ok⟩
  · intro strict _
    apply selection _ fragment strict
    intro a b same ok
    rw [show b .flow .ends = a .flow .ends from same .flow .ends (by intro eq; cases eq)]
    exact ok
  · intro _ a b pair ok
    rw [fold_bodies s.core fragment a b pair]
    exact ok

/-- Recheck exactly the explicit program returned by the source entry. -/
theorem checkedSource_rechecks (s : SourceProgram) (fragment : PassProgram s.core) (ir : ElaboratedProgram)
    (accepted : checkSource s = .ok ir) : checkElaborated ir = .ok () := by
  rw [checkSource_eq] at accepted
  cases verdict : checkProgram s.core with
  | error err => rw [verdict] at accepted; cases accepted
  | ok uv =>
    rw [verdict] at accepted
    cases accepted
    exact checkElaborated_passProgram s fragment verdict

end MojoGrimoire.Check.ManagedProgramPreservation
