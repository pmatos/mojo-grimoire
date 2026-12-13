import MojoGrimoire.Check.ElaborationDeinitEntry
import MojoGrimoire.Check.ElaborationPassBody
import MojoGrimoire.Check.ElaborationDecl
import MojoGrimoire.Check.EnvCases

/-!
A destructor whose body is any number of `pass` statements keeps its whole
verdict after elaboration, in the type and flow phases, folded or not. Its
elaboration drops every direct field of `self` that needs a drop before
the body, and `self` may still end by the destructor's fieldwise rule.
-/

namespace MojoGrimoire.Check.ReceiverPreservation

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame EntryPreservation
open FunctionExitPreservation PassBodyPreservation

/-- The exit of a body whose only binding is a `self` destroyed field by
field succeeds and changes nothing. -/
theorem fieldwise_exit (p : Program) (s : State) (w : VarState) (ds : List Name) (fw : Fieldwise w ds)
    (only : s.vars = [w]) : (checkExit p).run s = .ok ((), s) := by
  have ends := fieldwise_end p w ds fw
  have isMut : (Access.dying == Access.mutable) = false := rfl
  have con : (Access.dying == Access.constructing) = false := rfl
  unfold checkExit flowCheck flowCheckAt
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  next _ =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, only]
    simp [isMut, con, ends, fw.dying]
    rfl
  next _ => rfl

/-- A body whose checked block reaches its end live, records nothing and
exits cleanly has the verdict of its signature, origin and result alone. -/
theorem exit_verdict (p : Program) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool)
    (owner : Option (Option Name)) (resolved : List Name) (quiet : ∀ s ∈ fd.body, stmtExitOutside s = (none, false))
    (normal : checkSignature p fd = .ok () → ∃ t, (checkBlock p fd fd.body).run (initial p fd mode ph stage folds resolved) = .ok ((), t) ∧
      t.live = true ∧ t.events = [] ∧ (checkExit p).run t = .ok ((), t)) :
    checkBody p mode ph stage fd folds owner resolved = (do
      checkSignature p fd
      checkOrigin p fd (Thunk.mk fun _ => owner.any (fun o => resolvesBefore p (o, fd.name)))
      pure (if fd.result != .noneType || fd.origin.isSome then some (.missingReturn fd.name) else none,
        [])) := by
  cases h : checkSignature p fd with
  | error err => simp only [checkBody, h, Bind.bind, Except.bind]
  | ok tok =>
    obtain ⟨after, checked, alive, events, ex⟩ := normal h
    dsimp only [initial] at checked
    have noExit : exitOutside fd.body = none := by simp [exitOutside, blockExitOutside_quiet _ quiet]
    simp only [checkBody, h, StateT.run_bind, StateT.run_get, pure_bind, checked, noExit]
    have bindOK {α β : Type} (a : α) (next : α → Except CheckError β) : (Except.ok a >>= next) = next a := rfl
    simp only [bindOK, alive, Bool.not_true, Bool.false_eq_true, ite_false]
    cases (fd.result != Ty.noneType || fd.origin.isSome) <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, StateT.run_pure, StateT.run_bind, ex, bindOK, pure_bind,
        events]

/-- The elaboration of a destructor whose body is `n` passes: the preamble
that drops every field of `self` that needs a drop, then the passes. -/
theorem elabDeinit_passes (p : Program) (sd : StructDecl) (n : Nat) :
    elabDeinit p sd (passes n) =
      drops (union ((droppedFields sd).map selfField) []) (diff ((droppedFields sd).map selfField) []) ++ passes n := by
  have flat_id : ∀ l : List Place, List.flatMap (fun p => [p]) l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp [ih]
  have hps : paramSlots [Conv.mutable]
      [{ conv := .deinit, name := "self", ty := .struct sd.name }] = [] := by
    simp [paramSlots, needsDrop]
  have hpp : paramParts [Conv.mutable]
      [{ conv := .deinit, name := "self", ty := .struct sd.name }] [] = [] := by
    simp [paramParts]
  have hpd : paramParts [Conv.deinit]
      [{ conv := .deinit, name := "self", ty := .struct sd.name }] [] = [] := by
    simp [paramParts]
  have scanNil : ∀ k, (scanBlock p (paramEnv [⟨.deinit, "self", .struct sd.name⟩]) []
      (startHeld [⟨.deinit, "self", .struct sd.name⟩]) [] (List.replicate k .pass)).parts = [] := by
    intro k
    induction k with
    | zero => simp [scanBlock]
    | succ j ih => simp [List.replicate_succ, scanBlock, scanStmt, ih]
  have partsNil : keptParts [("self", sd.fields.map (·.1))]
      (assignedParts p (paramEnv [⟨.deinit, "self", .struct sd.name⟩]) [⟨.deinit, "self", .struct sd.name⟩]
        (passes n)) = [] := by
    simp [assignedParts, orderedParts, scanNil, keptParts]
  simp only [elabDeinit, temp_passes, partsNil, elabBody_live, declared_passes, List.reverse_nil, live_passes,
    deinit_params, slotsOf, MojoGrimoire.Elab.Slots.partsIn, union, List.filter_nil,
    List.append_nil, List.nil_append, flat_id, hps, hpp, hpd, readBlock_drops_passes]

theorem deinit_start (p : Program) (s : Name) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool) (resolved : List Name)
    (body : List Stmt) :
    (initial p (deinitDecl s body) mode ph stage folds resolved).vars = [dyingSelf (.struct s)] := rfl

theorem source_normal (p : Program) (s : Name) (n : Nat) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool)
    (resolved : List Name) :
    ∃ t, (checkBlock p (deinitDecl s (passes n)) (deinitDecl s (passes n)).body).run
        (initial p (deinitDecl s (passes n)) mode ph stage folds resolved) = .ok ((), t) ∧
      t.live = true ∧ t.events = [] ∧ (checkExit p).run t = .ok ((), t) := by
  let st := initial p (deinitDecl s (passes n)) mode ph stage folds resolved
  refine ⟨if n = 0 then st else {st with changes := []}, run_passes p _ n st, ?_, ?_, ?_⟩
  all_goals split
  · rfl
  · rfl
  · rfl
  · rfl
  · exact fieldwise_exit p _ _ [] (fieldwise_start _) rfl
  · exact fieldwise_exit p _ _ [] (fieldwise_start _) rfl

theorem lowered_normal (p env : Program) (sd : StructDecl) (found : findStruct env sd.name = some sd)
    (distinct : (sd.fields.map (·.1)).Nodup) (n : Nat) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool)
    (resolved : List Name) (phase : ph ≠ .inst) :
    ∃ t, (checkBlock env (deinitDecl sd.name (elabDeinit p sd (passes n)))
        (deinitDecl sd.name (elabDeinit p sd (passes n))).body).run
        (initial env (deinitDecl sd.name (elabDeinit p sd (passes n))) mode ph stage folds resolved) = .ok ((), t) ∧
      t.live = true ∧ t.events = [] ∧ (checkExit env).run t = .ok ((), t) := by
  let fd := deinitDecl sd.name (elabDeinit p sd (passes n))
  let st := initial env fd mode ph stage folds resolved
  obtain ⟨w, ch, ds, entry, fw⟩ := deinit_entry env fd sd found distinct st phase (deinit_start env _ _ _ _ _ _ _) [] []
  let mid := {st with vars := [w], changes := ch}
  refine ⟨if n = 0 then mid else {mid with changes := []}, ?_, ?_, ?_, ?_⟩
  · change (checkBlock env fd (elabDeinit p sd (passes n))).run st = _
    rw [elabDeinit_passes, checkBlock_append, StateT.run_bind, entry]
    exact run_passes env fd n mid
  all_goals split
  · rfl
  · rfl
  · rfl
  · rfl
  · exact fieldwise_exit env _ w ds fw rfl
  · exact fieldwise_exit env _ w ds fw rfl

/-- A destructor of `n` passes has the same verdict after elaboration, in
the type and flow phases, folded or not, when its struct is the one its
name finds and its fields have distinct names. -/
theorem deinit_pass_eq (p : Program) (sd : StructDecl) (found : findStruct p sd.name = some sd)
    (distinct : (sd.fields.map (·.1)).Nodup) (n : Nat) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool)
    (owner : Option (Option Name)) (phase : ph ≠ .inst) :
    checkBody (elabProgram p) mode ph stage (deinitDecl sd.name (elabDeinit p sd (passes n))) folds owner =
      checkBody p mode ph stage (deinitDecl sd.name (passes n)) folds owner := by
  have lowered : findStruct (elabProgram p) sd.name = some (elabStruct p sd) := by
    rw [DeclPreservation.findStruct_eq, found]; rfl
  have fields : (elabStruct p sd).fields = sd.fields := rfl
  have named : (elabStruct p sd).name = sd.name := rfl
  have run := lowered_normal p (elabProgram p) (elabStruct p sd) lowered (by rw [fields]; exact distinct) n mode ph
    stage folds (resolvedInOrder (elabProgram p)) phase
  rw [named] at run
  have same : elabDeinit p (elabStruct p sd) (passes n) = elabDeinit p sd (passes n) := by
    simp only [elabDeinit_passes, droppedFields, fields]
  rw [same] at run
  have quietExplicit : ∀ s ∈ (deinitDecl sd.name (elabDeinit p sd (passes n))).body,
      stmtExitOutside s = (none, false) := by
    intro s mem
    simp only [deinitDecl, elabDeinit_passes] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact quiet_drops _ _ _ s mem
    · exact quiet_pass_list n s mem
  rw [exit_verdict _ _ _ _ _ _ _ _ quietExplicit (fun _ => run),
    exit_verdict _ _ _ _ _ _ _ _ (quiet_pass_list n)
      (fun _ => source_normal p sd.name n mode ph stage folds (resolvedInOrder p))]
  have names : (elabProgram p).structs.map StructDecl.name = p.structs.map StructDecl.name := by
    simp [elabProgram, elabStruct]
  simp only [checkSignature, checkOrigin, deinitDecl, validTy_names _ _ names,
    typeError_names _ _ names]
  rfl

end MojoGrimoire.Check.ReceiverPreservation
