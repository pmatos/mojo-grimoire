import MojoGrimoire.Check.ElaborationFrame

/-!
The destruction statements inserted at entry to an ordinary function check
successfully in the real initial parameter state. In each type or flow pass,
every parameter starts with the ownership appropriate to its convention. The
body’s entry liveness chooses a subset of the managed parameters to destroy.
The block checker accepts the complete elaborated empty body at any accepted
signature, including functions with arbitrarily many owned arguments.
-/

namespace MojoGrimoire.Check.EntryPreservation

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame

/-- A whole, initialized variable held through owned or mutable access. -/
def Ready (x : Name) (s : State) : Prop :=
  ∃ ty access, (access = .owned ∨ access = .mutable) ∧ visible x s = some (whole x ty access)

/-- The selected place is a whole variable ready for destruction. -/
def ReadyPlace (q : Place) (s : State) : Prop := ∃ x, q = .var x ∧ Ready x s

/-- A ready root checks successfully and every different root retains its binding. -/
theorem ready_run (p : Program) (s : State) (x : Name) (c : Bool) (stage : s.phase ≠ .inst) (ready : Ready x s) :
  ∃ t, (checkDrop p (.var x) c).run s = .ok ((),t) ∧ t.phase = s.phase ∧
    ∀ y, x ≠ y → visible y t = visible y s := by
  obtain ⟨ty, access, own, found⟩ := ready
  obtain ⟨_, pre, post, hv, skip⟩ := List.find?_eq_some_iff_append.mp found
  let t := {s with vars := pre ++ vacant x ty [[]] access :: post}
  have exactDrop := drop_whole p s x ty access pre post (by simpa using skip) own stage c
  have same : {s with vars := pre ++ whole x ty access :: post} = s := by rw [← hv]
  rw [same] at exactDrop
  exact ⟨t, exactDrop, rfl, fun y h => checkDrop_keeps p y (.var x) c none h s () t exactDrop⟩

/-- The selected, initialized whole slots may be destroyed in any order. -/
theorem ready_map (p : Program) (sig : FunDecl) (s : State) (c : Place → Bool) (ps : List Place)
    (unique : ps.Nodup) (ready : ∀ q ∈ ps, ReadyPlace q s) (stage : s.phase ≠ .inst) :
    ∃ t, (checkBlock p sig (ps.map fun q => if c q then .dropIfPresent q else .drop q)).run s =
      .ok ((),t) ∧ t.phase = s.phase := by
  induction ps generalizing s with
  | nil => exact ⟨s, by simp only [List.map_nil, checkBlock_nil, StateT.run_pure]; rfl, rfl⟩
  | cons q rest ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp unique
    have later (a : Place) (h : a ∈ rest) := ready a (List.mem_cons_of_mem _ h)
    obtain ⟨x, rfl, root⟩ := ready q List.mem_cons_self
    let reset := {s with changes := []}
    obtain ⟨mid, step, phase, kept⟩ := ready_run p reset x (c (.var x)) stage root
    have next (a : Place) (h : a ∈ rest) : ReadyPlace a mid := by
      obtain ⟨y, rfl, ty, access, hown, vis⟩ := later a h
      have diff : x ≠ y := by intro eq; subst y; exact fresh h
      exact ⟨y, rfl, ty, access, hown, (kept y diff).trans vis⟩
    obtain ⟨t, ok, ph⟩ := ih mid distinct next (phase ▸ stage)
    refine ⟨t, ?_, ph.trans phase⟩
    simp only [List.map_cons, checkBlock_cons, stmt_drop, StateT.run_bind, StateT.run_modify,
      pure_bind]
    rw [step]; exact ok

/-- The selected, initialized whole slots may be destroyed in any order,
and a slot below another one is not destroyed twice. -/
theorem ready_drops (p : Program) (sig : FunDecl) (s : State) (owned ds : List Place) (c : Place → Bool)
    (unique : owned.Nodup) (ready : ∀ q ∈ owned, ds.contains q = true → ReadyPlace q s) (stage : s.phase ≠ .inst) :
    ∃ t, (checkBlock p sig (drops owned ds c)).run s = .ok ((),t) ∧ t.phase = s.phase := by
  unfold drops
  have uniq : (outerOnly (owned.filter (ds.contains ·))).Nodup :=
    (unique.filter (ds.contains ·)).filter _
  have hready : ∀ q ∈ outerOnly (owned.filter (ds.contains ·)), ReadyPlace q s := by
    intro q hq
    obtain ⟨hown, hdue⟩ := List.mem_filter.mp (mem_of_mem_outerOnly hq)
    exact ready q hown hdue
  exact ready_map p sig s c _ uniq hready stage
theorem paramName (prm : Param) : (paramState prm).name = prm.name := by cases h : prm.conv <;> simp [paramState, h]

theorem param_visible (ps : List Param) (names : (ps.map Param.name).Nodup) (prm : Param) (has : prm ∈ ps) :
  (ps.map paramState).find? (·.name == prm.name) = some (paramState prm) := by
  induction ps with
  | nil => cases has
  | cons a rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp names
    rcases List.mem_cons.mp has with rfl | later
    · simp [paramName]
    · have diff : a.name ≠ prm.name := fun eq => fresh (eq ▸ List.mem_map.mpr ⟨prm,later,rfl⟩)
      simp [paramName, diff, ih tail later]

theorem reverse_distinct {α : Type} {ps : List α} (distinct : ps.Nodup) : ps.reverse.Nodup :=
  List.pairwise_reverse.mpr (distinct.imp (fun e => Ne.symm e))

theorem ready_params (s : State) (ps : List Param) (distinct : (ps.map Param.name).Nodup)
    (x : Place) (mem : x ∈ ownedParams ps) : ReadyPlace x {s with vars := ps.reverse.map paramState} := by
  simp only [ownedParams, paramSlots, List.mem_map, List.mem_filter] at mem
  obtain ⟨prm, ⟨hp, kind⟩, rfl⟩ := mem
  have found := param_visible ps.reverse (by simpa using reverse_distinct distinct) prm (List.mem_reverse.mpr hp)
  cases conv : prm.conv <;> simp [conv] at kind
  all_goals first
    | exact ⟨prm.name, rfl, prm.ty, .owned, .inl rfl, by simpa [visible, paramState, conv, whole] using found⟩
    | exact ⟨prm.name, rfl, prm.ty, .mutable, .inr rfl, by simpa [visible, paramState, conv, whole] using found⟩

theorem owned_distinct (ps : List Param) (distinct : (ps.map Param.name).Nodup) : (ownedParams ps).Nodup := by
  have pairs := (List.pairwise_map.mp distinct).filter (fun (prm : Param) => [Conv.owned, .mutable].contains prm.conv && needsDrop prm.ty)
  exact pairs.map (S := fun a b : Place => a ≠ b) (fun prm => Place.var prm.name) (fun _ _ h e => h (Place.var.inj e))

theorem drops_entry (params locals entry : List Place) :
  drops (union params locals) (diff params entry) = drops params (diff params entry) := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  have hB : (List.filter (fun a => !params.contains a) locals).filter
      (fun a => (List.filter (fun x => !entry.contains x) params).contains a) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp only [List.mem_filter, Bool.not_eq_true'] at ha
    obtain ⟨-, hnot⟩ := ha
    have hnp : a ∉ params := by
      rw [List.contains_eq_mem] at hnot
      simpa using hnot
    rw [List.contains_eq_mem]
    simp [hnp]
  simp only [drops, union, diff, List.filter_append]
  rw [hB, List.append_nil]

/-- The actual checking of the destruction preamble succeeds on the initial
parameter state of every ordinary function with distinct parameter names. -/
theorem entry_accepts (p : Program) (sig : FunDecl) (s : State) (stage : s.phase ≠ .inst) (sl : Slots) (env : TyEnv)
    (body : List Stmt) (distinct : (sig.params.map Param.name).Nodup) :
    let params := (ownedParams sig.params).reverse
    let owned := union params (declaredBlock body).reverse
    let entry := (elabBlockLive ⟨p, sl, owned, env, params, false, []⟩ body sl.kept).1
    let start := {s with vars := sig.params.reverse.map paramState}
    ∃ t, (checkBlock p sig (drops owned (diff params entry))).run start = .ok ((),t) ∧ t.phase = s.phase := by
  intro params owned entry start
  change ∃ t, (checkBlock p sig (drops (union params (declaredBlock body).reverse) (diff params entry))).run start = _ ∧ _
  rw [drops_entry]
  exact ready_drops p sig start params _ _ (reverse_distinct (owned_distinct _ distinct))
    (fun q mem _ => ready_params s sig.params distinct q (List.mem_reverse.mp mem)) stage

theorem distinct_of_check (xs : List Name) (ok : checkDistinct xs = .ok ()) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [checkDistinct] at ok
    split at ok
    · cases ok
    · rename_i h; exact List.nodup_cons.mpr ⟨by simpa using h, ih ok⟩

theorem signature_distinct (p : Program) (fd : FunDecl) (ok : checkSignature p fd = .ok ()) :
    (fd.params.map Param.name).Nodup := by
  cases h : checkDistinct (fd.params.map Param.name) with
  | error err => simp only [checkSignature, h] at ok; cases ok
  | ok pair => exact distinct_of_check _ h

/-- `checkBlock` accepts the actual elaborated empty body, including every
inserted strict destruction of an unused owned argument. -/
theorem elabFun_empty_accepts (p : Program) (fd : FunDecl) (s : State) (stage : s.phase ≠ .inst)
    (body : fd.body = []) (signature : checkSignature p fd = .ok ())
    (resNone : fd.resultOut = none) :
    ∃ t, (checkBlock p fd (elabFun p fd).body).run {s with vars := fd.params.reverse.map paramState} = .ok ((),t) ∧
      t.phase = s.phase := by
  have partsNil : assignedParts p (paramEnv fd.params) fd.params [] = [] := by
    simp [assignedParts, orderedParts, scanBlock]
  have preamble := entry_accepts p fd s stage (slotsOf none [] fd.params) (paramEnv fd.params) [] (signature_distinct _ _ signature)
  cases hres : fd.resultOut with
  | none =>
    simpa [elabFun, hres, outResult_nil resNone, body, tempBlock, elabBody_live, elabBlockLive,
      List.append_nil, partsNil, assignedParts, orderedParts, scanBlock, scanStmt, declaredBlock, paramEnv,
      paramParts, slotsOf, paramSlots, MojoGrimoire.Elab.Slots.partsUnder] using preamble
  | some pp => simp [hres] at resNone

end MojoGrimoire.Check.EntryPreservation
