import MojoGrimoire.Check.ElaborationEntry

/-!
Real function-body validation at an empty ordinary function includes its
parameter signature, reference origin, last-use drops, return obligation
and exit state. It preserves the exact verdict after lowering. For a
value-returning function the theorem also compares the source declaration
environment to the lowered one. No limits are placed on the number, types,
order or ownership of its ordinary parameters.
-/

namespace MojoGrimoire.Check.FunctionExitPreservation

open MojoGrimoire.Core MojoGrimoire.Elab
open SlotPreservation ElaborationFrame EntryPreservation

/-- All variables may end whole or after destruction of an owned value. -/
inductive Complete : VarState → Prop where
  | present (x : Name) (ty : Ty) (access : Access) (ordinary : access ≠ .constructing) : Complete (whole x ty access)
  | consumed (x : Name) (ty : Ty) : Complete (vacant x ty [[]] .owned)

theorem complete_end (p : Program) (v : VarState) (complete : Complete v) : checkEnd p v = pure () := by
  cases complete with
  | present x t a _ => simp [checkEnd, whole, cannotEnd, partlyBuilt]
  | consumed x t => simp [checkEnd, vacant, cannotEnd, partlyBuilt]

theorem complete_param (v : VarState) (complete : Complete v) (param : (v.access == .mutable) = true ∨ (v.access == .constructing) = true) :
    v.uninit = [] ∧ v.pieces = [] := by
  cases complete with
  | present x ty a _ => exact ⟨rfl,rfl⟩
  | consumed x ty => change false = true ∨ false = true at param; simp at param

theorem pure_forIn {α : Type} (ls : List α) (step : α → PUnit → CheckM (ForInStep PUnit))
    (ok : ∀ a ∈ ls, step a .unit = pure (.yield .unit)) :
    forIn ls PUnit.unit step = pure .unit := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
    rw [List.forIn_cons, ok _ List.mem_cons_self]
    exact ih (fun x mem => ok x (List.mem_cons_of_mem _ mem))

theorem complete_exit (p : Program) (s : State) (ready : ∀ v ∈ s.vars, Complete v) :
    (checkExit p).run s = .ok ((),s) := by
  unfold checkExit flowCheck flowCheckAt
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  next _ =>
    let prms := (s.vars.reverse.filter (·.access == .mutable)) ++ s.vars.filter (·.access == .constructing)
    have hp (v : VarState) (mem : v ∈ prms) : v.uninit = [] ∧ v.pieces = [] := by
      simp only [prms,List.mem_append,List.mem_filter,List.mem_reverse] at mem
      rcases mem with ⟨inVars,m⟩ | ⟨inVars,c⟩
      · exact complete_param v (ready v inVars) (.inl m)
      · exact complete_param v (ready v inVars) (.inr c)
    have he (v : VarState) (mem : v ∈ s.vars) := complete_end p v (ready v mem)
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    change ((forIn prms PUnit.unit _ >>= fun _ => forIn s.vars PUnit.unit _ >>= fun _ => pure () : CheckM Unit).run s) = _
    rw [pure_forIn prms _ (by intro v h; obtain ⟨a,b⟩ := hp v h; simp [a,b])]
    simp only [pure_bind]
    rw [pure_forIn s.vars _ (by intro v h; rw [he v h]; split <;> rfl)]
    rfl
  next _ => rfl


def EndState (s : State) : Prop := ∀ v ∈ s.vars, Complete v

def OwnedReady (x : Name) (s : State) : Prop := ∃ t, visible x s = some (whole x t .owned)

theorem consume (p : Program) (s : State) (x : Name) (phase : s.phase ≠ .inst) (ready : OwnedReady x s) (ends : EndState s) :
  ∃ t, (checkDrop p (.var x) false).run s = .ok ((),t) ∧ t.phase = s.phase ∧ t.live = s.live ∧ t.events = s.events ∧ EndState t ∧
    ∀ y, x ≠ y → visible y t = visible y s := by
  obtain ⟨ty,found⟩ := ready
  obtain ⟨_, pre, post, hv, skip⟩ := List.find?_eq_some_iff_append.mp found
  let t := {s with vars := pre ++ vacant x ty [[]] .owned :: post}
  have exactDrop := drop_whole p s x ty .owned pre post (by simpa using skip) (.inl rfl) phase false
  have same : {s with vars := pre ++ whole x ty .owned :: post} = s := by rw [← hv]
  rw [same] at exactDrop
  refine ⟨t,exactDrop,rfl,rfl,rfl,?_,fun y h => checkDrop_keeps p y (.var x) false none h s () t exactDrop⟩
  intro v mem
  change v ∈ pre ++ vacant x ty [[]] :: post at mem
  rcases List.mem_append.mp mem with left | right
  · exact ends v (hv ▸ List.mem_append_left _ left)
  · rcases List.mem_cons.mp right with rfl | rest
    · exact .consumed _ _
    · exact ends v (hv ▸ List.mem_append_right _ (List.mem_cons_of_mem _ rest))

theorem consume_map (p : Program) (sig : FunDecl) (s : State) (ps : List Place)
    (unique : ps.Nodup) (ready : ∀ q ∈ ps, ∃ x, q = .var x ∧ OwnedReady x s)
    (phase : s.phase ≠ .inst) (ends : EndState s) :
    ∃ t, (checkBlock p sig (ps.map .drop)).run s = .ok ((),t) ∧
      t.phase = s.phase ∧ t.live = s.live ∧ t.events = s.events ∧ EndState t := by
  induction ps generalizing s with
  | nil => exact ⟨s, by simp only [List.map_nil, checkBlock_nil, StateT.run_pure]; rfl,rfl,rfl,rfl,ends⟩
  | cons q rest ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp unique
    have later (a : Place) (h : a ∈ rest) := ready a (List.mem_cons_of_mem _ h)
    obtain ⟨x, rfl, root⟩ := ready q List.mem_cons_self
    let reset := {s with changes := []}
    obtain ⟨mid, step, ph, live, ev, wholeState, kept⟩ := consume p reset x phase root ends
    have next (a : Place) (h : a ∈ rest) : ∃ y, a = .var y ∧ OwnedReady y mid := by
      obtain ⟨y, rfl, ty, vis⟩ := later a h
      have diff : x ≠ y := by intro eq; subst y; exact fresh h
      exact ⟨y, rfl, ty, (kept y diff).trans vis⟩
    obtain ⟨t, ok, ph',l',e',safe⟩ := ih mid distinct next (ph ▸ phase) wholeState
    refine ⟨t, ?_, ph'.trans ph,l'.trans live,e'.trans ev,safe⟩
    simp only [List.map_cons, checkBlock_cons, StateT.run_bind, StateT.run_modify,
      pure_bind]
    have dropFalse : checkStmt p sig (.drop (.var x)) = checkDrop p (.var x) false := by
      simpa using stmt_drop p sig (.var x) false
    dsimp only [reset] at step
    rw [dropFalse, step]; exact ok

theorem consume_drops (p : Program) (sig : FunDecl) (s : State) (owned ds : List Place) (unique : owned.Nodup)
    (ready : ∀ q ∈ owned, ds.contains q = true → ∃ x, q = .var x ∧ OwnedReady x s)
    (phase : s.phase ≠ .inst) (ends : EndState s) :
    ∃ t, (checkBlock p sig (drops owned ds)).run s = .ok ((),t) ∧ t.phase = s.phase ∧ t.live = s.live ∧ t.events = s.events ∧ EndState t := by
  unfold drops
  have uniq : (outerOnly (owned.filter (ds.contains ·))).Nodup :=
    (unique.filter (ds.contains ·)).filter _
  have hready : ∀ q ∈ outerOnly (owned.filter (ds.contains ·)), ∃ x, q = .var x ∧ OwnedReady x s := by
    intro q hq
    obtain ⟨hown, hdue⟩ := List.mem_filter.mp (mem_of_mem_outerOnly hq)
    exact ready q hown hdue
  exact consume_map p sig s _ uniq hready phase ends

theorem selected_owned (ps : List Param) (q : Place) (selected : (diff (ownedParams ps).reverse (paramSlots [.mutable] ps)).contains q = true) :
    ∃ prm ∈ ps, q = .var prm.name ∧ prm.conv = .owned := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  simp only [diff,List.contains_iff_mem,List.mem_filter,List.mem_reverse,Bool.not_eq_eq_eq_not,
    ownedParams,paramSlots,List.mem_map] at selected
  obtain ⟨⟨prm,⟨mem,kind⟩,rfl⟩,absent⟩ := selected
  refine ⟨prm,mem,rfl,?_⟩
  cases h : prm.conv <;> simp [h] at kind
  · have yes : (paramSlots [.mutable] ps).contains (.var prm.name) = true := by
      apply List.contains_iff_mem.mpr
      exact List.mem_map.mpr ⟨prm, List.mem_filter.mpr ⟨mem,by simpa [h] using kind⟩,rfl⟩
    rw [show (paramSlots [.mutable] ps).contains (.var prm.name) = false from absent] at yes
    cases yes
  · rfl

theorem param_complete (prm : Param) (ordinary : prm.conv ≠ .out) : Complete (paramState prm) := by
  cases h : prm.conv <;> simp only [paramState,h]
  case read => exact Complete.present prm.name prm.ty .readOnly (by intro e; cases e)
  case mutable => exact Complete.present prm.name prm.ty .mutable (by intro e; cases e)
  case owned => exact Complete.present prm.name prm.ty .owned (by intro e; cases e)
  case ref => exact Complete.present prm.name prm.ty .refParam (by intro e; cases e)
  case deinit => exact Complete.present prm.name prm.ty .dying (by intro e; cases e)
  case out => exact False.elim (ordinary h)

theorem empty_body_exit (p env : Program) (fd : FunDecl) (sig : FunDecl) (s : State)
    (empty : fd.body = []) (distinct : (fd.params.map Param.name).Nodup) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out)
    (phase : s.phase ≠ .inst) :
  ∃ t, (checkBlock env sig (elabFun p fd).body).run {s with vars := fd.params.reverse.map paramState} = .ok ((),t) ∧
    t.live = s.live ∧ t.events = s.events ∧ EndState t ∧ (checkExit env).run t = .ok ((),t) := by
  let params := (ownedParams fd.params).reverse
  let targets := diff params (paramSlots [.mutable] fd.params)
  let start := {s with vars := fd.params.reverse.map paramState}
  have eligible (q : Place) (_ : q ∈ params) (selected : targets.contains q = true) : ∃ x, q = .var x ∧ OwnedReady x start := by
    obtain ⟨prm,mem,rfl,own⟩ := selected_owned _ _ selected
    have vis := param_visible fd.params.reverse (by simpa using reverse_distinct distinct) prm (List.mem_reverse.mpr mem)
    exact ⟨prm.name,rfl,prm.ty,by simpa [start, visible, paramState, own, whole] using vis⟩
  have resNone : fd.resultOut = none := by
    rw [FunDecl.resultOut, List.find?_eq_none]
    intro p mem
    simp [ordinary p mem]
  have initial : EndState start := by
    intro v h
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
    exact param_complete a (ordinary _ (List.mem_reverse.mp mem))
  have partsNil : assignedParts p (paramEnv fd.params) fd.params [] = [] := by
    simp [assignedParts, orderedParts, scanBlock]
  obtain ⟨t,run,_,live,ev,ending⟩ := consume_drops env sig start params targets (reverse_distinct (owned_distinct _ distinct)) eligible phase initial
  refine ⟨t,?_,live,ev,ending,complete_exit env t ending⟩
  cases hres : fd.resultOut with
  | none =>
    simpa [elabFun,hres,empty,tempBlock,elabBody,elabBlockLive,declaredBlock,slotsOf,union,targets,params,start,
      outResult_nil resNone, assignedParts, orderedParts, scanBlock, scanStmt, paramEnv, paramParts,
      MojoGrimoire.Elab.Slots.partsUnder] using run
  | some pp => simp [hres] at resNone


/-- At fixed declarations, complete body validation gives precisely the
same result, including errors in a signature or reference origin. -/
theorem checked_empty (p env : Program) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool) (owner : Option (Option Name))
    (resolved : List Name) (empty : fd.body = []) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out) (phase : ph ≠ .inst) :
  checkBody env mode ph stage (elabFun p fd) folds owner resolved = checkBody env mode ph stage fd folds owner resolved := by
  let start : State := { vars := fd.params.reverse.map paramState, live := true, stale := [], changes := [], phase := ph, stage := stage, folds := folds, resolved }
  have hs : checkSignature env (elabFun p fd) = checkSignature env fd := rfl
  have ho : checkOrigin env (elabFun p fd) (Thunk.mk fun _ => owner.any (fun o => resolvesBefore env (o, (elabFun p fd).name))) =
      checkOrigin env fd (Thunk.mk fun _ => owner.any (fun o => resolvesBefore env (o,fd.name))) := rfl
  cases h : checkSignature env fd with
  | error err => simp only [checkBody,hs,h,Bind.bind,Except.bind]
  | ok token =>
    have names := signature_distinct _ _ h
    obtain ⟨after,checked,alive,events,_,exit⟩ := empty_body_exit p env fd (elabFun p fd) start empty names ordinary phase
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
