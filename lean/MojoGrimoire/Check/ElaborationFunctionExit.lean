import MojoGrimoire.Check.ElaborationDyingEntry
import MojoGrimoire.Check.EnvCases

/-!
Real function-body validation at an empty ordinary function includes its
parameter signature, reference origin, last-use drops, return obligation
and exit state. It preserves the exact verdict after lowering. For a
value-returning function the theorem also compares the source declaration
environment to the lowered one. No limits are placed on the number, types,
order or ownership of its ordinary parameters, and a `deinit` parameter
of a method dies field by field (#842).
-/

namespace MojoGrimoire.Check.FunctionExitPreservation

open MojoGrimoire.Core MojoGrimoire.Elab
open SlotPreservation ElaborationFrame EntryPreservation ReceiverPreservation

/-- The entry of an empty body without an `out` result drops the slots the
function owns, but those of its `mut` parameters. -/
theorem empty_body (p : Program) (fd : FunDecl) (empty : fd.body = []) (resNone : fd.resultOut = none) :
    (elabFun p fd).body = drops (ownedSlots p fd.params) (diff (ownedSlots p fd.params) (paramSlots [.mutable] fd.params)) := by
  simp [elabFun, resNone, empty, tempBlock, elabBody, elabBlockLive, declaredBlock, slotsOf, union, outResult_nil resNone,
    assignedParts, orderedParts, scanBlock, paramEnv, paramParts, keptParts, readBlock_drops,
    MojoGrimoire.Elab.Slots.partsUnder]

/-- The drops at the entry of an empty body pass the checker from the
initial state of distinct parameters, at declarations that keep the fields
of the source structs, and every variable that may end still may. -/
theorem entry_run (p env : Program) (sig : FunDecl) (params : List Param) (s : State)
    (distinct : (params.map Param.name).Nodup) (fields : SameFields p env) (phase : s.phase ≠ .inst) :
    ∃ t, (checkBlock env sig (drops (ownedSlots p params) (diff (ownedSlots p params) (paramSlots [.mutable] params)))).run
        {s with vars := params.reverse.map paramState} = .ok ((),t) ∧
      t.phase = s.phase ∧ t.live = s.live ∧ t.events = s.events ∧
      (EndState {s with vars := params.reverse.map paramState} → EndState t) := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  let start := {s with vars := params.reverse.map paramState}
  let targets := diff (ownedSlots p params) (paramSlots [.mutable] params)
  let ps := outerOnly ((ownedSlots p params).filter (targets.contains ·))
  have unique : ps.Nodup := ((ownedSlots_nodup p params distinct).filter _).filter _
  have seen (prm : Param) (mem : prm ∈ params) : visible prm.name start = some (paramState prm) :=
    param_visible params.reverse (by simpa using reverse_distinct distinct) prm (List.mem_reverse.mpr mem)
  have ready (q : Place) (mem : q ∈ ps) : EntrySlot env start ps q := by
    obtain ⟨owned, selected⟩ := List.mem_filter.mp (mem_of_mem_outerOnly mem)
    rcases mem_ownedSlots owned with ⟨prm, inParams, rfl, kind, needed⟩ |
        ⟨prm, inParams, dies, st, sd, f, t, typed, found, field, rfl⟩
    · rcases kind with own | mutable
      · exact .inl ⟨prm.name, rfl, prm.ty, by simpa [paramState, own, whole] using seen prm inParams⟩
      · have kept : (paramSlots [.mutable] params).contains (.var prm.name) = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨prm, List.mem_filter.mpr ⟨inParams, by simp [mutable, needed]⟩, rfl⟩)
        simp only [targets, diff, List.contains_iff_mem, List.mem_filter] at selected
        rw [kept] at selected
        cases selected.2
    · obtain ⟨sd', found', same⟩ := fields st sd found
      have named := (findStruct_some found').2
      have lookup : ∃ t', fieldTy sd' f = some t' := by
        rw [← same] at field
        cases h : sd'.fields.find? (·.1 == f) with
        | none => exact absurd (List.find?_eq_none.mp h _ field) (by simp)
        | some pair => exact ⟨pair.2, by simp [fieldTy, h]⟩
      obtain ⟨t', lookup⟩ := lookup
      exact .inr ⟨prm.name, f, paramState prm, sd', [], t', rfl, seen prm inParams,
        by simp [paramState, dies, typed, named], by rw [named]; exact found', lookup, fieldwise_param prm dies,
        fun _ _ none => by cases none⟩
  have shape : drops (ownedSlots p params) targets = ps.map .drop := by
    simp only [drops, ps]; rfl
  obtain ⟨t, run, ph, live, ev, ends⟩ := entry_map env sig ps start unique ready phase
  exact ⟨t, shape ▸ run, ph, live, ev, ends⟩

theorem param_complete (prm : Param) (ordinary : prm.conv ≠ .out) : Complete (paramState prm) := by
  cases h : prm.conv <;> simp only [paramState,h]
  case read => exact Complete.present prm.name prm.ty .readOnly (by intro e; cases e)
  case mutable => exact Complete.present prm.name prm.ty .mutable (by intro e; cases e)
  case owned => exact Complete.present prm.name prm.ty .owned (by intro e; cases e)
  case ref => exact Complete.present prm.name prm.ty .refParam (by intro e; cases e)
  case deinit => exact Complete.present prm.name prm.ty .dying (by intro e; cases e)
  case out => exact False.elim (ordinary h)

theorem resultOut_none (fd : FunDecl) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out) : fd.resultOut = none := by
  rw [FunDecl.resultOut, List.find?_eq_none]
  intro p mem
  simp [ordinary p mem]

theorem empty_body_exit (p env : Program) (fd : FunDecl) (sig : FunDecl) (s : State)
    (empty : fd.body = []) (distinct : (fd.params.map Param.name).Nodup) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out)
    (fields : SameFields p env) (phase : s.phase ≠ .inst) :
  ∃ t, (checkBlock env sig (elabFun p fd).body).run {s with vars := fd.params.reverse.map paramState} = .ok ((),t) ∧
    t.live = s.live ∧ t.events = s.events ∧ EndState t ∧ (checkExit env).run t = .ok ((),t) := by
  have initial : EndState {s with vars := fd.params.reverse.map paramState} := by
    intro v h
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
    exact param_complete a (ordinary _ (List.mem_reverse.mp mem))
  obtain ⟨t,run,_,live,ev,ending⟩ := entry_run p env sig fd.params s distinct fields phase
  rw [empty_body p fd empty (resultOut_none fd ordinary)]
  exact ⟨t,run,live,ev,ending initial,complete_exit env t (ending initial)⟩

/-- `checkBlock` accepts the actual elaborated empty body, including every
inserted strict destruction of an unused owned argument and of each field
of a `deinit` parameter. -/
theorem elabFun_empty_accepts (p : Program) (fd : FunDecl) (s : State) (stage : s.phase ≠ .inst)
    (body : fd.body = []) (signature : checkSignature p fd = .ok ())
    (resNone : fd.resultOut = none) :
    ∃ t, (checkBlock p fd (elabFun p fd).body).run {s with vars := fd.params.reverse.map paramState} = .ok ((),t) ∧
      t.phase = s.phase := by
  obtain ⟨t,run,ph,_⟩ := entry_run p p fd fd.params s (signature_distinct _ _ signature) (sameFields_refl p) stage
  rw [empty_body p fd body resNone]
  exact ⟨t,run,ph⟩

/-- At fixed declarations, complete body validation gives precisely the
same result, including errors in a signature or reference origin. -/
theorem checked_empty (p env : Program) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool) (owner : Option (Option Name))
    (empty : fd.body = []) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out) (fields : SameFields p env) (phase : ph ≠ .inst) :
  checkBody env mode ph stage (elabFun p fd) folds owner = checkBody env mode ph stage fd folds owner := by
  let start : State := { vars := fd.params.reverse.map paramState, live := true, stale := [], changes := [], phase := ph, stage := stage, folds := folds }
  have hs : checkSignature env (elabFun p fd) = checkSignature env fd := rfl
  have ho : checkOrigin env (elabFun p fd) (Thunk.mk fun _ => owner.any (fun o => resolvesBefore env (o, (elabFun p fd).name))) =
      checkOrigin env fd (Thunk.mk fun _ => owner.any (fun o => resolvesBefore env (o,fd.name))) := rfl
  cases h : checkSignature env fd with
  | error err => simp only [checkBody,hs,h,Bind.bind,Except.bind]
  | ok token =>
    have names := signature_distinct _ _ h
    obtain ⟨after,checked,alive,events,_,exit⟩ := empty_body_exit p env fd (elabFun p fd) start empty names ordinary fields phase
    have orig : (checkBlock env fd fd.body).run start = .ok ((),start) := by simp only [empty,checkBlock_nil,StateT.run_pure]; rfl
    have ini : EndState start := by
      intro v mem
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
      exact param_complete a (ordinary _ (List.mem_reverse.mp ma))
    have ex := complete_exit env start ini
    have bs := bodyStates_of_no_out fd ordinary
    have bs' : bodyStates (elabFun p fd) = fd.params.reverse.map paramState := bs
    simp only [checkBody,bs,bs',hs,ho,h]
    congr 1
    funext token
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    change (checkBlock env (elabFun p fd) (elabFun p fd).body).run start = .ok ((),after) at checked
    dsimp only [start] at checked orig
    rw [checked,orig]
    have bindOK {α β : Type} (a : α) (next : α → Except CheckError β) : (Except.ok a >>= next) = next a := rfl
    simp only [bindOK]
    change after.live = true at alive
    change after.events = [] at events
    have nr : (elabFun p fd).result = fd.result := rfl
    have nm : (elabFun p fd).name = fd.name := rfl
    simp only [alive, Bool.not_true, Bool.false_eq_true, ite_false,nr,nm]
    by_cases nonvoid : (fd.result != Ty.noneType) = true
    · simp only [nonvoid,ite_true,StateT.run_pure,pure_bind,events]
    · dsimp only [start] at ex
      simp only [nonvoid,Bool.false_eq_true,ite_false,StateT.run_bind,exit,ex,bindOK,StateT.run_pure,pure_bind,events]

end MojoGrimoire.Check.FunctionExitPreservation
