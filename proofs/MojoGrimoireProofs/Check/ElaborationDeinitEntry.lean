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

/-- The `self` of a destructor once its direct fields `ds` are destroyed
whole: only those fields are uninitialized or moved out, no part held
lies under one of them, the whole value is held only before any field is
destroyed, and nothing was built from its fields. -/
structure Fieldwise (v : VarState) (ds : List Name) : Prop where
  dying : v.access = .dying
  uninit : ∀ u ∈ v.uninit, ∃ d ∈ ds, u = [d]
  moved : ∀ m ∈ v.moved, ∃ d ∈ ds, m = [d]
  whole : [] ∈ v.held → v.held = [[]] ∧ ds = []
  held : ∀ h ∈ v.held, ∀ d ∈ ds, h.head? ≠ some d
  pieces : v.pieces = []

/-- The `self` of `deinit self` on entry. -/
def dyingSelf (t : Ty) : VarState := paramState ⟨.deinit, "self", t⟩

/-- A `deinit` parameter on entry holds every field. -/
theorem fieldwise_param (prm : Param) (dies : prm.conv = .deinit) : Fieldwise (paramState prm) [] where
  dying := by simp [paramState, dies]
  uninit u h := by simp [paramState, dies] at h
  moved m h := by simp [paramState, dies] at h
  whole _ := by simp [paramState, dies]
  held _ _ d h := by cases h
  pieces := by simp [paramState, dies]

theorem fieldwise_start (t : Ty) : Fieldwise (dyingSelf t) [] := fieldwise_param _ rfl

theorem not_prefix_single (d f : Name) (ne : d ≠ f) : [d].isPrefixOf [f] = false := by
  simp [List.isPrefixOf, ne]

theorem fresh_single (ds : List Name) (f : Name) (fresh : f ∉ ds) (u : Path) (h : ∃ d ∈ ds, u = [d]) :
    u.isPrefixOf [f] = false ∧ [f].isPrefixOf u = false := by
  obtain ⟨d, mem, rfl⟩ := h
  have ne : d ≠ f := fun eq => fresh (eq ▸ mem)
  exact ⟨not_prefix_single d f ne, not_prefix_single f d (Ne.symm ne)⟩

theorem fieldwise_initialized (v : VarState) (ds : List Name) (fw : Fieldwise v ds) (f : Name) (fresh : f ∉ ds) :
    initialized v.uninit [f] = true := by
  simp only [initialized, List.all_eq_true]
  intro u mem
  obtain ⟨a, b⟩ := fresh_single ds f fresh u (fw.uninit u mem)
  simp [a, b]

/-- A further direct field of a `self` destroyed field by field may itself
be destroyed: none of its parts is uninitialized, moved out or built. -/
theorem fieldwise_mayEnd (p : Program) (v : VarState) (ds : List Name) (fw : Fieldwise v ds) (f : Name)
    (fresh : f ∉ ds) : mayEndPart p v [f] = true := by
  have us : partsWithin [f] v.uninit = [] := by
    have none : v.uninit.any (·.isPrefixOf [f]) = false :=
      List.any_eq_false.mpr fun u mem => by simp [(fresh_single ds f fresh u (fw.uninit u mem)).1]
    simp only [partsWithin, none, below]
    simp only [Bool.false_eq_true, ite_false, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro u mem
    simp [(fresh_single ds f fresh u (fw.uninit u mem)).2]
  have ms : atOrBelow [f] v.moved = [] := by
    simp only [atOrBelow, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro m mem
    simp [(fresh_single ds f fresh m (fw.moved m mem)).2]
  have aboveMoved : above [f] v.moved = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m mem
    simp [(fresh_single ds f fresh m (fw.moved m mem)).1]
  unfold mayEndPart cannotEndPart
  simp only [us, ms, fw.pieces, aboveMoved]
  simp [atOrBelow, cannotEnd, partlyBuilt]

theorem initPart_whole (p : Program) (t : Ty) (f : Name) :
    initPart p [[]] t [f] = ((fieldNames p t).filter (· != f)).map ([·]) := by
  simp [initPart, remainder, List.isPrefixOf, partTy]

theorem initPart_parts (p : Program) (hs : List Path) (t : Ty) (f : Name) (none : [] ∉ hs) :
    initPart p hs t [f] = hs.filter (![f].isPrefixOf ·) := by
  have absent : (hs.filter (![f].isPrefixOf ·)).find? (·.isPrefixOf [f]) = Option.none := by
    apply List.find?_eq_none.mpr
    intro h mem
    obtain ⟨inHs, away⟩ := List.mem_filter.mp mem
    cases h with
    | nil => exact absurd inHs none
    | cons g rest =>
      cases rest with
      | nil => simp_all [List.isPrefixOf]; exact Ne.symm mem
      | cons g' rest' => simp [List.isPrefixOf]
  simp only [initPart, absent]

/-- Destroying a further direct field keeps `self` destroyed field by field. -/
theorem fieldwise_moved (p : Program) (v : VarState) (ds : List Name) (fw : Fieldwise v ds) (f : Name)
    (fresh : f ∉ ds) : Fieldwise (movedPart p v [f]) (f :: ds) := by
  have away (h : Path) (mem : h ∈ v.held) (outside : [f].isPrefixOf h = false) : ∀ d ∈ f :: ds, h.head? ≠ some d := by
    intro d dmem
    rcases List.mem_cons.mp dmem with rfl | later
    · cases h with
      | nil => simp
      | cons g rest => intro eq; simp at eq; subst eq; simp [List.isPrefixOf] at outside
    · exact fw.held h mem d later
  have heldParts : ([] ∉ (movedPart p v [f]).held) ∧
      ∀ h ∈ (movedPart p v [f]).held, ∀ d ∈ f :: ds, h.head? ≠ some d := by
    change [] ∉ initPart p v.held v.ty [f] ∧ ∀ h ∈ initPart p v.held v.ty [f], ∀ d ∈ f :: ds, h.head? ≠ some d
    by_cases hw : [] ∈ v.held
    · obtain ⟨eq, rfl⟩ := fw.whole hw
      rw [eq, initPart_whole]
      constructor
      · simp
      · intro h mem d dmem
        obtain ⟨g, gmem, rfl⟩ := List.mem_map.mp mem
        have ne : g ≠ f := by simpa using (List.mem_filter.mp gmem).2
        simp only [List.mem_singleton] at dmem
        subst dmem; simpa using ne
    · rw [initPart_parts p v.held v.ty f hw]
      constructor
      · intro mem; exact hw (List.mem_filter.mp mem).1
      · intro h mem
        obtain ⟨inHeld, keep⟩ := List.mem_filter.mp mem
        exact away h inHeld (by simpa using keep)
  refine ⟨fw.dying, ?_, ?_, ?_, heldParts.2, ?_⟩
  · intro u mem
    change u ∈ uninitialize v.uninit [f] at mem
    unfold uninitialize at mem
    split at mem
    · obtain ⟨d, dmem, eq⟩ := fw.uninit u mem; exact ⟨d, List.mem_cons_of_mem _ dmem, eq⟩
    · rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨f, List.mem_cons_self, rfl⟩
      · obtain ⟨d, dmem, eq⟩ := fw.uninit u (List.mem_filter.mp rest).1
        exact ⟨d, List.mem_cons_of_mem _ dmem, eq⟩
  · intro m mem
    change m ∈ [f] :: v.moved at mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨f, List.mem_cons_self, rfl⟩
    · obtain ⟨d, dmem, eq⟩ := fw.moved m rest; exact ⟨d, List.mem_cons_of_mem _ dmem, eq⟩
  · intro mem; exact absurd mem heldParts.1
  · change v.pieces.filter _ = []; rw [fw.pieces]; rfl

/-- The place of the direct field `f` of the variable `x`. -/
abbrev paramField (x f : Name) : Place := .field (.var x) f

/-- The place of the direct field `f` of `self`. -/
abbrev selfField (f : Name) : Place := paramField "self" f

/-- The statement that destroys the place `q`, conditionally when `c q`. -/
abbrev dropStmt (c : Place → Bool) (q : Place) : Stmt := if c q then .dropIfPresent q else .drop q

/-- The direct fields of `sd` that a destructor drops as slots of their own. -/
def droppedFields (sd : StructDecl) : List Name := (sd.fields.filter (needsDrop ·.2)).map (·.1)

theorem deinit_params (sd : StructDecl) :
    (sd.fields.filter (needsDrop ·.2)).map (Place.field (.var "self") ·.1) = (droppedFields sd).map selfField := by
  simp [droppedFields, selfField]

theorem outerOnly_selfFields (fs : List Name) (l : List Place) :
    outerOnly ((fs.filter fun f => l.contains (selfField f)).map selfField) =
      (fs.filter fun f => l.contains (selfField f)).map selfField := by
  unfold outerOnly
  apply List.filter_eq_self.mpr
  intro q hq
  rw [Bool.not_eq_true', List.any_eq_false]
  intro p hp below
  rw [List.mem_map] at hq hp
  obtain ⟨f, -, rfl⟩ := hq
  obtain ⟨g, -, rfl⟩ := hp
  simp [belowPlace, splitPlace, splitPlace.indexed] at below

theorem drops_fields (fs : List Name) (d : List Place) (c : Place → Bool) :
    drops (fs.map selfField) d c = (fs.filter fun f => d.contains (selfField f)).map fun f => dropStmt c (selfField f) := by
  unfold drops
  rw [List.filter_map]
  simp only [Function.comp_def]
  rw [outerOnly_selfFields, List.map_map]
  rfl

theorem dropped_nodup (sd : StructDecl) (distinct : (sd.fields.map (·.1)).Nodup) : (droppedFields sd).Nodup :=
  distinct.sublist (List.filter_sublist.map _)

theorem dropped_typed (sd : StructDecl) (f : Name) (mem : f ∈ droppedFields sd) : ∃ t, fieldTy sd f = some t := by
  obtain ⟨pair, inFields, rfl⟩ := List.mem_map.mp mem
  have has : (sd.fields.find? (·.1 == pair.1)).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨pair, (List.mem_filter.mp inFields).1, by simp⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp has
  exact ⟨x.2, by simp [fieldTy, hx]⟩

end MojoGrimoire.Check.ReceiverPreservation
