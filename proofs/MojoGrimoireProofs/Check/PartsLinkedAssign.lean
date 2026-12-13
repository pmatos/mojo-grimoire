import MojoGrimoireProofs.Check.PartsLinked
import MojoGrimoireProofs.Check.PartSplit
import MojoGrimoire.Check.Block

/-!
An assignment to a part keeps the invariant `PartsLinked` of the record
of its variable. The record after the assignment is the one that the check
of an assignment sets (`MojoGrimoire.Check.checkAssign`): the part is
initialized, may hold a value, and is no longer moved, and each
uninitialized part strictly above it is built from its fields down to it.
When the assignment builds the whole `self` of `__init__`, the root stops
being a piece; nothing is then uninitialized. The touched parts play no
part in the invariant. The part must be a path along the fields of the
variable's type, and the program's structs must each name a field once.

A part strictly above the assigned part is a piece when an uninitialized
part is at or above it; otherwise it keeps the witness of an uninitialized
part below it that is not below the assigned part, or the parts that may
hold a value hold all of it (`assigned_above`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The pieces that assigning `q` leaves, before the root of a whole `self`
is dropped. -/
theorem mem_assignedPieces {v : VarState} {q c : Path} :
    c ∈ union (v.pieces.filter (!q.isPrefixOf ·)) ((above q v.uninit).flatMap (piecesTo · q)) ↔
      (c ∈ v.pieces ∧ ¬ q <+: c) ∨ c ∈ (above q v.uninit).flatMap (piecesTo · q) := by
  simp [mem_union, isPrefixOf_eq_false_iff]

/-- Assigning `q` builds each part from an uninitialized part above `q`
down to the part above `q`. -/
theorem mem_assignedPieces_of_uninit {v : VarState} {q c u : Path} (mu : u ∈ v.uninit)
    (uc : u <+: c) (cq : c <+: q) (ne : c ≠ q) :
    c ∈ union (v.pieces.filter (!q.isPrefixOf ·)) ((above q v.uninit).flatMap (piecesTo · q)) := by
  refine mem_assignedPieces.mpr (Or.inr (List.mem_flatMap.mpr ⟨u, mem_above mu (uc.trans cq) ?_, mem_piecesTo uc cq ne⟩))
  intro eq
  subst eq
  exact ne (cq.eq_of_length_le uc.length_le)

/-- The uninitialized parts and those that may hold a value after an
assignment to a valid part cover the variable. -/
theorem assigned_covered {prog : Program} {start : Nat} {v : VarState} {q : Path}
    (linked : PartsLinked prog start v) (valid : ValidPath prog v.ty q) :
    holdsAll prog v.ty (initPart prog v.uninit v.ty q ++ uninitialize v.held q) [] = true := by
  refine holdsAll_trans linked.covered (fun _ _ pre => by simp at pre) fun x mx _ => ?_
  have down : ∃ y ∈ uninitialize v.held q, y <+: q :=
    prefix_uninitialize.mpr (Or.inr (List.prefix_refl _))
  rcases List.mem_append.mp mx with mx | mx
  · by_cases qx : q <+: x
    · obtain ⟨y, my, up⟩ := down
      exact holdsAll_of_prefix (List.mem_append_right _ my) (up.trans qx)
    · by_cases xq : x <+: q
      · have ne : x ≠ q := fun eq => qx (eq ▸ List.prefix_refl _)
        obtain ⟨y, my, up⟩ := down
        refine holdsAll_split xq valid (fun c f r g eq xc field gf => ?_)
          ⟨y, List.mem_append_right _ my, up⟩
        exact ⟨_, List.mem_append_left _
          (mem_initPart_of_split linked.apart mx xq ne eq xc field gf), List.prefix_refl _⟩
      · exact holdsAll_of_prefix
          (List.mem_append_left _ (mem_initPart_of_apart mx ⟨xq, qx⟩)) (List.prefix_refl _)
  · obtain ⟨y, my, up⟩ := prefix_uninitialize (p := q).mpr (Or.inl ⟨x, mx, List.prefix_refl x⟩)
    exact holdsAll_of_prefix (List.mem_append_right _ my) up

/-- A piece that assigning `q` builds stays a piece, or it is the root of
a whole `self` and the parts that may hold a value hold all of it. -/
theorem assigned_piece {prog : Program} {start : Nat} {v : VarState} {q c : Path}
    (linked : PartsLinked prog start v) (valid : ValidPath prog v.ty q) (whole : Bool)
    (empty : whole = true → initPart prog v.uninit v.ty q = [])
    (mem : c ∈ union (v.pieces.filter (!q.isPrefixOf ·)) ((above q v.uninit).flatMap (piecesTo · q))) :
    c ∈ (if whole then (union (v.pieces.filter (!q.isPrefixOf ·))
        ((above q v.uninit).flatMap (piecesTo · q))).filter (!·.isEmpty)
      else union (v.pieces.filter (!q.isPrefixOf ·)) ((above q v.uninit).flatMap (piecesTo · q))) ∨
      holdsAll prog v.ty (uninitialize v.held q) c = true := by
  cases whole with
  | false => exact Or.inl mem
  | true =>
    by_cases root : c = []
    · subst root
      have := assigned_covered linked valid
      rw [empty rfl, List.nil_append] at this
      exact Or.inr this
    · exact Or.inl (List.mem_filter.mpr ⟨mem, by simpa using root⟩)

/-- After an assignment to `q`, a part strictly above `q` is a piece, or
a part below it is moved out, or the parts that may hold a value hold all
of it. -/
theorem assigned_above {prog : Program} {start : Nat} {v : VarState} {q c : Path}
    (linked : PartsLinked prog start v) (valid : ValidPath prog v.ty q) (whole : Bool)
    (empty : whole = true → initPart prog v.uninit v.ty q = [])
    (cq : c <+: q) (ne : c ≠ q) (deep : start ≤ c.length) :
    c ∈ (if whole then (union (v.pieces.filter (!q.isPrefixOf ·))
        ((above q v.uninit).flatMap (piecesTo · q))).filter (!·.isEmpty)
      else union (v.pieces.filter (!q.isPrefixOf ·)) ((above q v.uninit).flatMap (piecesTo · q))) ∨
      (∃ m ∈ v.moved.filter (!q.isPrefixOf ·), c <+: m ∧ start < m.length) ∨
      holdsAll prog v.ty (uninitialize v.held q) c = true := by
  have short : c.length < q.length :=
    Nat.lt_of_le_of_ne cq.length_le fun eq => ne (cq.eq_of_length eq)
  have qc : ¬ q <+: c := fun qc => by have := qc.length_le; omega
  have piece {c : Path} (mem : c ∈ union (v.pieces.filter (!q.isPrefixOf ·))
      ((above q v.uninit).flatMap (piecesTo · q))) := assigned_piece linked valid whole empty mem
  by_cases upper : ∃ u ∈ v.uninit, u <+: c
  · obtain ⟨u, mu, uc⟩ := upper
    exact (piece (mem_assignedPieces_of_uninit mu uc cq ne)).imp_right Or.inr
  by_cases lower : ∃ x ∈ v.uninit, c <+: x ∧ x ≠ c ∧ ¬ q <+: x
  · obtain ⟨x, mx, cx, xc, qx⟩ := lower
    rcases linked.uninitSplit x mx c cx xc.symm deep with old | ⟨m, mm, cm, mx', long⟩
    · exact (piece (mem_assignedPieces.mpr (Or.inl ⟨old, qc⟩))).imp_right Or.inr
    · refine Or.inr (Or.inl ⟨m, List.mem_filter.mpr ⟨mm, ?_⟩, cm, long⟩)
      simpa [isPrefixOf_eq_false_iff] using fun qm => qx (qm.trans mx')
  refine Or.inr (Or.inr (holdsAll_mono
    (holdsAll_below linked.covered List.nil_prefix (valid.prefix cq)) fun x mx related => ?_))
  rcases List.mem_append.mp mx with mx | mx
  · rcases related with xc | cx
    · exact absurd ⟨x, mx, xc⟩ upper
    · by_cases qx : q <+: x
      · exact prefix_uninitialize.mpr (Or.inr qx)
      · by_cases same : x = c
        · exact absurd ⟨x, mx, same ▸ List.prefix_refl _⟩ upper
        · exact absurd ⟨x, mx, cx, same, qx⟩ lower
  · exact prefix_uninitialize.mpr (Or.inl ⟨x, mx, List.prefix_refl _⟩)

/-- An assignment to a valid part keeps the invariant, whatever it marks
touched. `whole` is whether it builds the whole `self` of `__init__`,
which it does only when nothing stays uninitialized. -/
theorem PartsLinked.assigned {prog : Program} {start : Nat} {v : VarState} {q : Path}
    (distinct : ∀ t, (fieldNames prog t).Nodup) (linked : PartsLinked prog start v)
    (valid : ValidPath prog v.ty q) (touched : List Path) (whole : Bool)
    (empty : whole = true → initPart prog v.uninit v.ty q = []) :
    PartsLinked prog start { v with
      uninit := initPart prog v.uninit v.ty q
      moved := v.moved.filter (!q.isPrefixOf ·)
      held := uninitialize v.held q
      touched := touched
      pieces := if whole then (union (v.pieces.filter (!q.isPrefixOf ·))
          ((above q v.uninit).flatMap (piecesTo · q))).filter (!·.isEmpty)
        else union (v.pieces.filter (!q.isPrefixOf ·)) ((above q v.uninit).flatMap (piecesTo · q)) } where
  apart := initPart_apart distinct linked.apart v.ty q
  heldApart := uninitialize_apart linked.heldApart q
  covered := assigned_covered linked valid
  valid h mem := by
    rcases mem_uninitialize mem with rfl | mh
    · exact valid
    · exact linked.valid h mh
  uninitSplit u mem c pre ne deep := by
    have notWhole : whole = false := by
      cases whole
      · rfl
      · simp [empty rfl] at mem
    subst notWhole
    simp only [Bool.false_eq_true, ite_false]
    rcases mem_initPart linked.apart mem with ⟨mu, off⟩ |
        ⟨a, ma, aq, aNe, c0, f, r, g, eq, ac0, _, _, rfl⟩
    · rcases linked.uninitSplit u mu c pre ne deep with old | ⟨m, mm, cm, mu', long⟩
      · exact Or.inl (mem_assignedPieces.mpr (Or.inl ⟨old, fun qc => off.2 (qc.trans pre)⟩))
      · refine Or.inr ⟨m, List.mem_filter.mpr ⟨mm, ?_⟩, cm, mu', long⟩
        simpa [isPrefixOf_eq_false_iff] using fun qm => off.2 (qm.trans mu')
    · have cc0 : c <+: c0 := by
        rcases List.prefix_concat_iff.mp pre with same | shorter
        · exact absurd same ne
        · exact shorter
      have c0q : c0 <+: q := ⟨f :: r, eq.symm⟩
      have c0short : c0.length < q.length := by rw [eq]; simp
      have aShort : a.length < q.length :=
        Nat.lt_of_le_of_ne aq.length_le fun len => aNe (aq.eq_of_length len)
      have cne : c ≠ q := fun same => by have := cc0.length_le; rw [same] at this; omega
      by_cases order : a.length ≤ c.length
      · exact Or.inl (mem_assignedPieces_of_uninit ma
          (List.prefix_of_prefix_length_le ac0 cc0 order) (cc0.trans c0q) cne)
      · have ca : c <+: a := List.prefix_of_prefix_length_le cc0 ac0 (by omega)
        have can : c ≠ a := fun same => order (same ▸ Nat.le_refl _)
        rcases linked.uninitSplit a ma c ca can deep with old | ⟨m, mm, cm, ma', long⟩
        · refine Or.inl (mem_assignedPieces.mpr (Or.inl ⟨old, fun qc => ?_⟩))
          have := qc.length_le
          omega
        · refine Or.inr ⟨m, List.mem_filter.mpr ⟨mm, ?_⟩, cm,
            ma'.trans (ac0.trans (List.prefix_append _ _)), long⟩
          simp only [Bool.not_eq_true', isPrefixOf_eq_false_iff]
          intro qm
          have := qm.length_le
          have := ma'.length_le
          omega
  heldSplit h mem c pre ne deep := by
    by_cases qc : q <+: c
    · obtain ⟨y, my, up⟩ := prefix_uninitialize (us := v.held).mpr (Or.inr (List.prefix_refl q))
      exact Or.inr (Or.inr (holdsAll_of_prefix my (up.trans qc)))
    by_cases cq : c <+: q
    · exact assigned_above linked valid whole empty cq (fun same => qc (same ▸ List.prefix_refl _)) deep
    rcases mem_uninitialize mem with rfl | mh
    · exact absurd pre cq
    rcases linked.heldSplit h mh c pre ne deep with old | ⟨m, mm, cm, long⟩ | all
    · exact (assigned_piece linked valid whole empty
        (mem_assignedPieces.mpr (Or.inl ⟨old, qc⟩))).imp_right Or.inr
    · by_cases qm : q <+: m
      · rcases List.prefix_or_prefix_of_prefix cm qm with cq' | qc'
        · exact absurd cq' cq
        · exact absurd qc' qc
      · refine Or.inr (Or.inl ⟨m, List.mem_filter.mpr ⟨mm, ?_⟩, cm, long⟩)
        simpa [isPrefixOf_eq_false_iff] using qm
    · exact Or.inr (Or.inr (holdsAll_mono all fun x mx _ =>
        prefix_uninitialize.mpr (Or.inl ⟨x, mx, List.prefix_refl _⟩)))

/-- The record that the check of an assignment to the part `path` of `v`
sets has the invariant. -/
theorem PartsLinked.assignedRecord {prog : Program} {start : Nat} {v : VarState} {path : Path}
    (distinct : ∀ t, (fieldNames prog t).Nodup) (linked : PartsLinked prog start v)
    (valid : ValidPath prog v.ty path) :
    PartsLinked prog start
      (let uninit := initPart prog v.uninit v.ty path
       let outside (us : List Path) := us.filter (!path.isPrefixOf ·)
       let pieces := union (outside v.pieces) ((above path v.uninit).flatMap (piecesTo · path))
       let whole := v.access == .constructing && v.name == "self" && !v.moved.contains [] && uninit.isEmpty
       { v with uninit, moved := outside v.moved, held := uninitialize v.held path,
                touched := union (outside v.touched) (above path v.held),
                pieces := if whole then pieces.filter (!·.isEmpty) else pieces }) :=
  PartsLinked.assigned distinct linked valid _ _ fun whole => by
    simp only [Bool.and_eq_true] at whole
    exact List.isEmpty_iff.mp whole.2

/-- The `out self` of a method that is not `__init__` starts with a record
that does not have the invariant; assigning it whole sets a record that
does. -/
theorem PartsLinked.outSelfAssigned (prog : Program) (start : Nat) (prm : Param) :
    PartsLinked prog start
      (let v := outSelfState prm
       let path : Path := []
       let uninit := initPart prog v.uninit v.ty path
       let outside (us : List Path) := us.filter (!path.isPrefixOf ·)
       let pieces := union (outside v.pieces) ((above path v.uninit).flatMap (piecesTo · path))
       let whole := v.access == .constructing && v.name == "self" && !v.moved.contains [] && uninit.isEmpty
       { v with uninit, moved := outside v.moved, held := uninitialize v.held path,
                touched := union (outside v.touched) (above path v.held),
                pieces := if whole then pieces.filter (!·.isEmpty) else pieces }) := by
  have empty : initPart prog [] Ty.noneType [] = [] := rfl
  simp only [outSelfState, empty]
  cases whole : (Access.constructing == Access.constructing && prm.name == "self" &&
      !([] : List Path).contains [] && ([] : List Path).isEmpty) <;>
    simp [uninitialize, union, above, piecesTo] <;> exact PartsLinked.whole ..

end MojoGrimoire.Check
