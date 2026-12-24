import MojoGrimoireProofs.Check.ElaborationEntry

/-!
The `self` of a destructor is destroyed field by field, and so is a
`deinit` parameter of a method (#842). Elaboration drops
each direct field that needs a drop as a slot of its own, before the body
when it is not live on entry to the body. After any set of distinct direct fields is
destroyed whole, `self` keeps a record that allows a further direct field to
be destroyed and allows `self` to end, under the destructor's fieldwise rule
(`checkEnd` from depth 1). The preamble of an elaborated destructor passes
the checker from the real initial state of every destructor.
-/

namespace MojoGrimoire.Check.ReceiverPreservation

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame EntryPreservation

/-- A `self` destroyed field by field may end, by the destructor's rule. -/
theorem fieldwise_end (p : Program) (v : VarState) (ds : List Name) (fw : Fieldwise v ds) :
    checkEnd p v = pure () := by
  have start : (if v.access == .dying then 1 else 0) = 1 := by rw [fw.dying]; rfl
  have ms : v.moved.filter (fun m => 1 == 0 || 1 < m.length) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m mem
    obtain ⟨d, _, rfl⟩ := fw.moved m mem
    simp
  have rebuilt : (v.moved.any fun q => q.length == 1 && v.pieces.contains q &&
      !(partsWithin q v.held).isEmpty) = false := by simp [fw.pieces]
  have built : partlyBuilt p v.ty v.uninit v.held v.pieces 1 = false := by
    simp only [partlyBuilt, fw.pieces, List.any_nil, Bool.or_false]
    apply List.any_eq_false.mpr
    intro u mem
    obtain ⟨d, inDs, rfl⟩ := fw.uninit u mem
    simp only [Bool.and_eq_true, not_and, Bool.not_eq_true]
    intro _
    apply List.any_eq_false.mpr
    intro h hmem
    cases h with
    | nil => exact absurd ((fw.whole hmem).2 ▸ inDs) (by simp)
    | cons g rest =>
      have ne : g ≠ d := fun eq => fw.held _ hmem d inDs (by simp [eq])
      simp [initialized, List.isPrefixOf, Ne.symm ne, ne]
  unfold checkEnd
  simp only [start, cannotEnd, ms, rebuilt, built]
  simp

theorem paramField_type (p : Program) (s : State) (sd : StructDecl) (found : findStruct p sd.name = some sd)
    (v : VarState) (x : Name) (named : v.name = x) (typed : v.ty = .struct sd.name) (before after : List VarState)
    (skip : ∀ a ∈ before, a.name ≠ v.name) (f : Name) (t : Ty) (field : fieldTy sd f = some t) :
    (placeTy p (paramField x f)).run {s with vars := before ++ v :: after} =
      .ok (t, {s with vars := before ++ v :: after}) := by
  have empty : before.find? (·.name == v.name) = none := by simpa using skip
  subst named
  simp [placeTy, placeTy.liftM, lookup, findVar, empty, typed, fieldOf, found, field]
  rfl

/-- A further direct field of a variable destroyed field by field is
destroyed by a strict or conditional drop, with an exact resulting state. -/
theorem drop_field (p : Program) (s : State) (sd : StructDecl) (found : findStruct p sd.name = some sd)
    (v : VarState) (ds : List Name) (fw : Fieldwise v ds) (x : Name) (named : v.name = x) (typed : v.ty = .struct sd.name)
    (before after : List VarState) (skip : ∀ a ∈ before, a.name ≠ v.name) (stage : s.phase ≠ .inst)
    (f : Name) (t : Ty) (field : fieldTy sd f = some t) (fresh : f ∉ ds) (conditional : Bool) :
    (checkDrop p (paramField x f) conditional).run {s with vars := before ++ v :: after} =
      .ok ((), {s with vars := before ++ movedPart p v [f] :: after}) := by
  apply drop_visible p s v (paramField x f) [f] before after (by simp [splitPlace, splitPlace.indexed, named])
    skip stage t (paramField_type p s sd found v x named typed before after skip f t field) rfl
  · rw [fw.dying]
  · rw [fw.dying]; rfl
  · simp [fieldwise_initialized v ds fw f fresh]
  · exact fieldwise_mayEnd p v ds fw f fresh

/-- Distinct direct fields of a variable, none destroyed yet, are destroyed
in order, strictly or conditionally. The resulting variable is still
destroyed field by field, with exactly those fields added. -/
theorem field_drops (p : Program) (sig : FunDecl) (sd : StructDecl) (found : findStruct p sd.name = some sd)
    (c : Place → Bool) (fs : List Name) (distinct : fs.Nodup) (typedFields : ∀ f ∈ fs, ∃ t, fieldTy sd f = some t)
    (s : State) (v : VarState) (ds : List Name) (fw : Fieldwise v ds) (x : Name) (named : v.name = x)
    (typed : v.ty = .struct sd.name) (before after : List VarState) (skip : ∀ a ∈ before, a.name ≠ x)
    (stage : s.phase ≠ .inst) (disjoint : ∀ f ∈ fs, f ∉ ds) (hv : s.vars = before ++ v :: after) :
    ∃ w ch, (checkBlock p sig (fs.map fun f => dropStmt c (paramField x f))).run s =
        .ok ((), {s with vars := before ++ w :: after, changes := ch}) ∧ Fieldwise w (fs.reverse ++ ds) := by
  induction fs generalizing s v ds with
  | nil =>
    refine ⟨v, s.changes, ?_, by simpa using fw⟩
    simp only [List.map_nil, checkBlock_nil]
    rw [← hv]; rfl
  | cons f rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    obtain ⟨t, field⟩ := typedFields f List.mem_cons_self
    have notDropped : f ∉ ds := disjoint f List.mem_cons_self
    let reset := {s with changes := []}
    have same : {reset with vars := before ++ v :: after} = reset := by
      simp only [reset]; rw [← hv]
    have step := drop_field p reset sd found v ds fw x named typed before after (by rw [named]; exact skip)
      stage f t field notDropped (c (paramField x f))
    rw [same] at step
    let mid := {reset with vars := before ++ movedPart p v [f] :: after}
    obtain ⟨w, ch, run, fw'⟩ := ih tail (fun g mem => typedFields g (List.mem_cons_of_mem _ mem)) mid
      (movedPart p v [f]) (f :: ds) (fieldwise_moved p v ds fw f notDropped) named typed stage
      (fun g mem dmem => by
        rcases List.mem_cons.mp dmem with rfl | later
        · exact fresh mem
        · exact disjoint g (List.mem_cons_of_mem _ mem) later) rfl
    refine ⟨w, ch, ?_, by simpa using fw'⟩
    simp only [List.map_cons, checkBlock_cons, StateT.run_bind]
    change ((checkStmt p sig (dropStmt c (paramField x f))).run reset >>= fun pair =>
      (checkBlock p sig (rest.map fun f => dropStmt c (paramField x f))).run pair.2) = _
    rw [show checkStmt p sig (dropStmt c (paramField x f)) = checkDrop p (paramField x f) (c (paramField x f)) from
      stmt_drop p sig _ _, step]
    exact run

/-- The destruction preamble of an elaborated destructor passes the checker
from the real initial state of `deinit self`, whatever its body keeps alive
on entry: every field of `self` it drops is a distinct direct field. The
resulting `self` is destroyed field by field. -/
theorem deinit_entry (p : Program) (sig : FunDecl) (sd : StructDecl) (found : findStruct p sd.name = some sd)
    (distinct : (sd.fields.map (·.1)).Nodup) (s : State) (stage : s.phase ≠ .inst)
    (hv : s.vars = [dyingSelf (.struct sd.name)]) (locals entry : List Place) :
    ∃ w ch ds, (checkBlock p sig (drops (union ((droppedFields sd).map selfField) locals)
        (diff ((droppedFields sd).map selfField) entry))).run s = .ok ((), {s with vars := [w], changes := ch}) ∧
      Fieldwise w ds := by
  rw [drops_entry, drops_fields]
  have sub : ((droppedFields sd).filter fun f => (diff ((droppedFields sd).map selfField) entry).contains (selfField f)).Sublist
      (droppedFields sd) := List.filter_sublist
  obtain ⟨w, ch, run, fw⟩ := field_drops p sig sd found _ _ ((dropped_nodup sd distinct).sublist sub)
    (fun f mem => dropped_typed sd f (sub.subset mem)) s _ [] (fieldwise_start _) "self" rfl rfl [] []
    (fun _ h => by cases h) stage (fun _ _ h => by cases h) hv
  exact ⟨w, ch, _, by simpa using run, fw⟩

end MojoGrimoire.Check.ReceiverPreservation
