import MojoGrimoire.Check.ElaborationEmptyBody
import MojoGrimoire.Check.EnvCases

/-!
Any sequence of source `pass` statements has the same lifetime obligations
as an empty body. In the explicit program, the unused owned parameters end
first, then each pass clears the transient record of operand changes. The
complete type or flow verdict, including missing returns, is preserved.
-/

namespace MojoGrimoire.Check.PassBodyPreservation

open MojoGrimoire.Core MojoGrimoire.Elab
open SlotPreservation ElaborationFrame EntryPreservation FunctionExitPreservation

abbrev passes (n : Nat) := List.replicate n Stmt.pass

theorem check_pass (p : Program) (fd : FunDecl) : checkStmt p fd .pass = pure () := by
  rw [checkStmt]
  · rfl
  · intro _ _ _ a; cases a
  · intro _ _ a; cases a

theorem run_passes (p : Program) (fd : FunDecl) (n : Nat) (s : State) :
  (checkBlock p fd (passes n)).run s = .ok ((),if n = 0 then s else {s with changes := []}) := by
  induction n generalizing s with
  | zero => simp [passes,checkBlock]; rfl
  | succ n ih =>
    simp only [passes,List.replicate_succ,checkBlock,check_pass,pure_bind,Nat.succ_ne_zero,ite_false]
    change (checkBlock p fd (passes n)).run {s with changes := []} = _
    rw [ih]
    split <;> rfl

theorem append_blocks (p : Program) (fd : FunDecl) (xs ys : List Stmt) :
   checkBlock p fd (xs ++ ys) = (checkBlock p fd xs >>= fun _ => checkBlock p fd ys) := by
  induction xs with
  | nil => simp only [List.nil_append,checkBlock,pure_bind]
  | cons a xs ih => simp only [List.cons_append,checkBlock,ih,bind_assoc]

theorem temp_passes (p : Program) (env : TyEnv) (k n : Nat) : tempBlock p env k (passes n) = (passes n,k) := by
  induction n with
  | zero => simp [passes,tempBlock]
  | succ n ih => simp only [passes,List.replicate_succ,tempBlock,tempStmt,scopeAfter]; rw [ih]; rfl

theorem declared_passes (n : Nat) : declaredBlock (passes n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [passes,List.replicate_succ,declaredBlock,declared]; rw [ih]; rfl

theorem live_passes (ctx : Ctx) (n : Nat) (after : List Place) : elabBlockLive ctx (passes n) after = (after,passes n) := by
  induction n with
  | zero => simp [passes,elabBlockLive]
  | succ n ih =>
    simp only [passes,List.replicate_succ,elabBlockLive,elabStmtLive,scopeAfter]
    change (liveStmt ctx.prog ctx.sl ctx.env .pass (elabBlockLive ctx (passes n) after).1,
      [Stmt.pass] ++ (elabBlockLive ctx (passes n) after).2) = _
    rw [ih];rfl

/-- Skipping the entry drop of the out result runs through a block of
`pass` statements unchanged. -/
theorem skipEntry_append_passes (r : Name) (d : List Stmt) (n : Nat) :
    skipEntry r (d ++ passes n) = skipEntry r d ++ passes n := by
  induction d generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n => rfl
  | cons s rest ih =>
    cases s with
    | drop p =>
      cases p with
      | var x =>
        simp only [List.cons_append, skipEntry]
        split <;> simp [ih]
      | field q f => rfl
      | index q i => rfl
      | transferred q => rfl
    | _ => rfl

theorem lowered_passes (p : Program) (fd : FunDecl) (n : Nat) (body : fd.body = passes n) :
    (elabFun p fd).body = (elabFun p {fd with body := []}).body ++ passes n := by
  have h' : ({fd with body := []} : FunDecl).resultOut = fd.resultOut := rfl
  have scanNil : ∀ n, (scanBlock p (List.map (fun prm => (prm.name, prm.ty)) fd.params) []
      (startHeld fd.params) [] (List.replicate n .pass)).parts = [] := by
    intro k
    induction k with
    | zero => simp [scanBlock]
    | succ j ih => simp [List.replicate_succ, scanBlock, scanStmt, ih]
  have partsNil : assignedParts p (List.map (fun prm => (prm.name, prm.ty)) fd.params) fd.params
      (List.replicate n .pass) = [] := by
    simp [assignedParts, orderedParts, scanNil]
  have partsNilEmpty : assignedParts p (List.map (fun prm => (prm.name, prm.ty)) fd.params) fd.params [] = [] := by
    simp [assignedParts, orderedParts, scanBlock]
  cases h : fd.resultOut with
  | none =>
    simp [elabFun,h,h',outResult,body,elabBody_live,temp_passes,declared_passes,live_passes,tempBlock,elabBlockLive,
      declaredBlock,passes,partsNil,partsNilEmpty,paramParts,paramEnv,slotsOf,paramSlots,keptParts,
      readBlock_drops,readBlock_drops_passes,
      MojoGrimoire.Elab.Slots.partsIn]
  | some po =>
    simp [elabFun,h,h',outResult,body,elabBody_live,temp_passes,declared_passes,live_passes,tempBlock,elabBlockLive,
      declaredBlock,skipEntry_append_passes,partsNil,partsNilEmpty,paramParts,paramEnv,slotsOf,paramSlots,keptParts,
      readBlock_drops,readBlock_drops_passes,
      MojoGrimoire.Elab.Slots.partsIn]


def initial (fd : FunDecl) (_mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool) (resolved : List Name) : State :=
  {vars := bodyStates fd, live := true, stale := [], changes := [], phase := ph, stage := stage, folds := folds, resolved}

def NormalExit (p : Program) (fd : FunDecl) (s : State) : Prop :=
    ∃ t, (checkBlock p fd fd.body).run s = .ok ((),t) ∧ t.live = true ∧ t.events = [] ∧ EndState t

theorem normal_verdict (p : Program) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool) (owner : Option (Option Name))
    (resolved : List Name) (quiet : ∀ s ∈ fd.body, stmtExitOutside s = (none, false))
    (normal : checkSignature p fd = .ok () → NormalExit p fd (initial fd mode ph stage folds resolved)) :
  checkBody p mode ph stage fd folds owner resolved = (do
    checkSignature p fd
    checkOrigin p fd (Thunk.mk fun _ => owner.any (fun o => resolvesBefore p (o,fd.name)))
    pure (if fd.result != .noneType || fd.origin.isSome then some (.missingReturn fd.name) else none,
      [])) := by
  cases h : checkSignature p fd with
  | error err => simp only [checkBody,h,Bind.bind,Except.bind]
  | ok tok =>
    obtain ⟨after,checked,alive,events,he⟩ := normal h
    have ex := complete_exit p after he
    dsimp only [initial] at checked
    have noExit : exitOutside fd.body = none := by simp [exitOutside, blockExitOutside_quiet _ quiet]
    simp only [checkBody,h,StateT.run_bind,StateT.run_get,pure_bind,checked,noExit]
    have bindOK {α β : Type} (a : α) (next : α → Except CheckError β) : (Except.ok a >>= next) = next a := rfl
    simp only [bindOK,alive,Bool.not_true,Bool.false_eq_true,ite_false]
    cases (fd.result != Ty.noneType || fd.origin.isSome) <;>
      simp only [Bool.false_eq_true,ite_true,ite_false,StateT.run_pure,StateT.run_bind,ex,bindOK,pure_bind,events]

theorem pass_normal (p : Program) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool)
    (resolved : List Name) (n : Nat) (body : fd.body = passes n) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out) :
    NormalExit p fd (initial fd mode ph stage folds resolved) := by
  have bs := bodyStates_of_no_out fd ordinary
  simp only [initial, bs]
  let s : State := { vars := fd.params.reverse.map paramState, live := true, stale := [], changes := [], phase := ph, stage := stage, folds := folds, resolved }
  change NormalExit p fd s
  refine ⟨s, ?_,rfl,rfl,?_⟩
  · change (checkBlock p fd fd.body).run s = _
    rw [body,run_passes]
    split <;> rfl
  · intro v h
    obtain ⟨prm,mem,rfl⟩ := List.mem_map.mp h
    exact param_complete prm (ordinary _ (List.mem_reverse.mp mem))

theorem explicit_normal (p env : Program) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool)
    (resolved : List Name) (n : Nat) (body : fd.body = passes n) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out)
    (fields : SameFields p env) (phase : ph ≠ .inst) (signature : checkSignature env (elabFun p fd) = .ok ()) :
    NormalExit env (elabFun p fd) (initial (elabFun p fd) mode ph stage folds resolved) := by
  have bs0 := bodyStates_of_no_out fd ordinary
  have bs : bodyStates (elabFun p fd) = fd.params.reverse.map paramState := bs0
  simp only [initial, bs]
  let s : State := { vars := fd.params.reverse.map paramState, live := true, stale := [], changes := [], phase := ph, stage := stage, folds := folds, resolved }
  change NormalExit env (elabFun p fd) s
  let f := {fd with body := []}
  have distinct := signature_distinct _ _ signature
  obtain ⟨t,run,live,events,ends,_⟩ := empty_body_exit p env f (elabFun p fd) s rfl distinct ordinary fields phase
  change (checkBlock env (elabFun p fd) (elabFun p f).body).run s = .ok ((),t) at run
  cases n
  all_goals
    unfold NormalExit
    rw [lowered_passes _ _ _ body,append_blocks,StateT.run_bind]
  · refine ⟨t,?_,live,events,ends⟩
    change ((checkBlock env (elabFun p fd) (elabFun p f).body).run s >>= _) = _
    rw [run]; change (checkBlock env (elabFun p fd) (passes 0)).run t = _
    exact run_passes _ _ _ _
  · rename_i k
    refine ⟨{t with changes := []},?_,live,events,ends⟩
    change ((checkBlock env (elabFun p fd) (elabFun p f).body).run s >>= _) = _
    rw [run]; change (checkBlock env (elabFun p fd) (passes (k+1))).run t = _
    exact run_passes _ _ _ _

theorem mem_skipEntry (r : Name) (b : List Stmt) {s : Stmt} (h : s ∈ skipEntry r b) : s ∈ b := by
  fun_induction skipEntry r b <;> simp_all
  rcases h with h | h
  · exact .inl h
  · rename_i ih; exact .inr (ih h)

/-- `pass` statements hold no `break`, `continue` or `return`. -/
theorem quiet_pass_list (n : Nat) : ∀ s ∈ passes n, stmtExitOutside s = (none, false) := by
  intro s mem
  rw [List.eq_of_mem_replicate mem]; rfl

/-- Drops hold no `break`, `continue` or `return`. -/
theorem quiet_drops (owned d : List Place) (ifPresent : Place → Bool) :
    ∀ s ∈ drops owned d ifPresent, stmtExitOutside s = (none, false) := by
  intro s mem
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp mem
  split <;> rfl

/-- The explicit form of an empty body only destroys values. -/
theorem quiet_elabBody_nil (p : Program) (sl : Slots) (env : TyEnv) (params entry : List Place) :
    ∀ s ∈ elabBody p sl env params [] entry, stmtExitOutside s = (none, false) := by
  intro s mem
  simp only [elabBody_live, elabBlockLive, List.append_nil] at mem
  exact quiet_drops _ _ _ s mem

/-- The explicit body of a function whose body is empty only destroys
values, so it holds no `break`, `continue` or `return`. -/
theorem quiet_empty (p : Program) (fd : FunDecl) :
    ∀ s ∈ (elabFun p {fd with body := []}).body, stmtExitOutside s = (none, false) := by
  intro s mem
  simp only [elabFun, tempBlock, elabBody_live, elabBlockLive, List.append_nil, readBlock_drops, ite_self] at mem
  split at mem
  · exact quiet_drops _ _ _ s (mem_skipEntry _ _ mem)
  · exact quiet_drops _ _ _ s mem

/-- A body of `pass` statements holds no `break`, `continue` or `return`,
and neither does its explicit body. -/
theorem quiet_passes (p : Program) (fd : FunDecl) (n : Nat) (body : fd.body = passes n) :
    (∀ s ∈ fd.body, stmtExitOutside s = (none, false)) ∧
      ∀ s ∈ (elabFun p fd).body, stmtExitOutside s = (none, false) := by
  have pass := quiet_pass_list n
  refine ⟨body ▸ pass, ?_⟩
  rw [lowered_passes _ _ _ body]
  intro s mem
  rcases List.mem_append.mp mem with mem | mem
  · exact quiet_empty p fd s mem
  · exact pass s mem

theorem pass_body_eq (p : Program) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool) (owner : Option (Option Name))
    (n : Nat) (body : fd.body = passes n) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out) (noOrigin : fd.origin = none) (phase : ph ≠ .inst) :
    checkBody (elabProgram p) mode ph stage (elabFun p fd) folds owner = checkBody p mode ph stage fd folds owner := by
  obtain ⟨quietSource, quietExplicit⟩ := quiet_passes p fd n body
  rw [normal_verdict _ _ _ _ _ _ _ _ quietExplicit
      (explicit_normal p _ fd mode ph stage folds _ n body ordinary (sameFields_elabProgram p) phase),
    normal_verdict _ _ _ _ _ _ _ _ quietSource (fun _ => pass_normal p fd mode ph stage folds _ n body ordinary)]
  have names : (elabProgram p).structs.map StructDecl.name = p.structs.map StructDecl.name := by simp [elabProgram,elabStruct]
  simp only [checkSignature,checkOrigin,elabFun,noOrigin,validTy_names _ _ names,
    typeError_names _ _ names]

/-- A method's signature with no origin is checked the same in the explicit
program, whatever the test of a `read` parameter used by value. -/
theorem methodSignature_noOrigin (p : Program) (s : Name) (fd : FunDecl) (t u : Thunk Bool)
    (noOrigin : fd.origin = none) :
    methodSignature (elabProgram p) s (elabFun p fd) t = methodSignature p s fd u := by
  have op : operatorMisfit (elabFun p fd) = operatorMisfit fd := rfl
  have shape : checkMethodShape s (elabFun p fd) = checkMethodShape s fd := rfl
  have names : (elabProgram p).structs.map StructDecl.name = p.structs.map StructDecl.name := by
    simp [elabProgram,elabStruct]
  have nm : (elabFun p fd).name = fd.name := rfl
  have ps : (elabFun p fd).params = fd.params := rfl
  unfold methodSignature
  rw [op, shape, nm, ps, memberParams_names _ _ names]
  simp only [checkSignature,originNames,elabFun,noOrigin,Option.getD_none,validTy_names _ _ names,
    typeError_names _ _ names,ownedByValue,List.any_nil,Bool.false_and,Bool.false_eq_true,ite_false]

end MojoGrimoire.Check.PassBodyPreservation
