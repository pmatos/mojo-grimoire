import MojoGrimoireProofs.Check.ElaborationFrame

/-!
The destruction statements inserted at entry to an ordinary function check
successfully in the real initial parameter state. In each type or flow pass,
every parameter starts with the ownership appropriate to its convention. The
block checker accepts the drops of any distinct whole variables held with
owned or mutable access, in any order. The body’s entry liveness chooses a
subset of the slots that a function owns to destroy, for any body; that
the checker accepts the drops of such a subset, the fields of its `deinit`
parameters among them, is `FunctionExitPreservation.entry_accepts` (#919).
-/

namespace MojoGrimoire.Check.EntryPreservation

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame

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

end MojoGrimoire.Check.EntryPreservation
