import MojoGrimoireProofs.Check.PartsLinked
import MojoGrimoireProofs.Check.PartSplit
import MojoGrimoireProofs.Check.ElaborationFrame
import MojoGrimoireProofs.Check.AcceptedStructs

/-!
A transfer out of a part keeps the invariant `PartsLinked` of the record
of its variable. The record after the transfer is
`MojoGrimoire.Check.ElaborationFrame.movedPart`, which a move and a destruction of a part
both leave (`move_visible`, `drop_visible`). The part must be a path along
the fields of the variable's type, and the program's structs must each
name a field once, so that the parts the transfer splits off stay apart;
an accepted program does (`accepted_fields_distinct`).

Every part strictly above the moved part has the moved part below it, so
it is split by a move. A part that may hold a value and is apart from the
moved part keeps the witness it had; one that the transfer splits off is
a field of a part strictly above the moved part.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core ElaborationFrame

/-- A part strictly above `q` and deep enough is split by the move of `q`. -/
theorem moved_above {start : Nat} {c q : Path} (pre : c <+: q) (ne : c ≠ q) (deep : start ≤ c.length) :
    c <+: q ∧ start < q.length := by
  refine ⟨pre, ?_⟩
  have := Nat.lt_of_le_of_ne pre.length_le fun eq => ne (pre.eq_of_length eq)
  omega

/-- A transfer out of a valid part keeps the invariant. -/
theorem PartsLinked.moved {prog : Program} {start : Nat} {v : VarState} {q : Path}
    (distinct : ∀ t, (fieldNames prog t).Nodup) (linked : PartsLinked prog start v)
    (valid : ValidPath prog v.ty q) :
    PartsLinked prog start (movedPart prog v q) where
  apart := uninitialize_apart linked.apart q
  heldApart := initPart_apart distinct linked.heldApart v.ty q
  covered := by
    refine holdsAll_trans linked.covered (fun _ _ pre => by simp at pre) fun x mx vx => ?_
    simp only [movedPart]
    have down : ∃ y ∈ uninitialize v.uninit q, y <+: q :=
      prefix_uninitialize.mpr (Or.inr (List.prefix_refl _))
    rcases List.mem_append.mp mx with mx | mx
    · obtain ⟨y, my, up⟩ := prefix_uninitialize (p := q).mpr (Or.inl ⟨x, mx, List.prefix_refl x⟩)
      exact holdsAll_of_prefix (List.mem_append_left _ my) up
    · by_cases xq : x <+: q
      · by_cases same : x = q
        · obtain ⟨y, my, up⟩ := down
          exact holdsAll_of_prefix (List.mem_append_left _ my) (same ▸ up)
        · obtain ⟨y, my, up⟩ := down
          refine holdsAll_split xq valid (fun c f r g eq xc field gf => ?_)
            ⟨y, List.mem_append_left _ my, up⟩
          exact ⟨_, List.mem_append_right _
            (mem_initPart_of_split linked.heldApart mx xq same eq xc field gf), List.prefix_refl _⟩
      · by_cases qx : q <+: x
        · obtain ⟨y, my, up⟩ := down
          exact holdsAll_of_prefix (List.mem_append_left _ my) (up.trans qx)
        · exact holdsAll_of_prefix
            (List.mem_append_right _ (mem_initPart_of_apart mx ⟨xq, qx⟩)) (List.prefix_refl _)
  valid h mem := by
    rcases mem_initPart linked.heldApart mem with ⟨mh, _⟩ | ⟨a, _, _, _, c, f, r, g, eq, _, field, _, rfl⟩
    · exact linked.valid h mh
    · exact (valid.prefix ⟨f :: r, eq.symm⟩).field field
  uninitSplit u mem c pre ne deep := by
    simp only [movedPart]
    rcases mem_uninitialize mem with rfl | mu
    · exact Or.inr ⟨u, List.mem_cons_self .., (moved_above pre ne deep).1, List.prefix_refl _,
        (moved_above pre ne deep).2⟩
    · rcases linked.uninitSplit u mu c pre ne deep with piece | ⟨m, mm, cm, mu', long⟩
      · refine Or.inl (List.mem_filter.mpr ⟨piece, ?_⟩)
        simp only [Bool.not_eq_true', isPrefixOf_eq_false_iff]
        intro qc
        have := uninitialize_below linked.apart mem (qc.trans pre)
        subst this
        exact ne (qc.eq_of_length_le pre.length_le).symm
      · exact Or.inr ⟨m, List.mem_cons_of_mem _ mm, cm, mu', long⟩
  heldSplit h mem c pre ne deep := by
    simp only [movedPart]
    rcases mem_initPart linked.heldApart mem with ⟨mh, off⟩ | ⟨a, _, _, _, c0, f, r, g, eq, _, _, _, rfl⟩
    · have cq : ¬ q <+: c := fun qc => off.2 (qc.trans pre)
      rcases linked.heldSplit h mh c pre ne deep with piece | ⟨m, mm, cm, long⟩ | all
      · refine Or.inl (List.mem_filter.mpr ⟨piece, ?_⟩)
        simpa [isPrefixOf_eq_false_iff] using cq
      · exact Or.inr (Or.inl ⟨m, List.mem_cons_of_mem _ mm, cm, long⟩)
      · by_cases above : c <+: q
        · have := moved_above above (fun eq => cq (eq ▸ List.prefix_refl _)) deep
          exact Or.inr (Or.inl ⟨q, List.mem_cons_self .., this.1, this.2⟩)
        · refine Or.inr (Or.inr (holdsAll_mono all fun x mx related => ?_))
          rcases related with xc | cx
          · have := apart_eq linked.heldApart mx mh (xc.trans pre)
            subst this
            exact absurd (xc.eq_of_length_le pre.length_le).symm ne
          · exact ⟨x, mem_initPart_of_apart mx (Apart.below ⟨cq, above⟩ cx |> fun h => ⟨h.2, h.1⟩),
              List.prefix_refl _⟩
    · have cc0 : c <+: c0 := by
        rcases List.prefix_concat_iff.mp pre with same | shorter
        · exact absurd same ne
        · exact shorter
      have cq : c <+: q := cc0.trans ⟨f :: r, eq.symm⟩
      have short : c.length < q.length := by
        have := cc0.length_le
        rw [eq]
        simp
        omega
      exact Or.inr (Or.inl ⟨q, List.mem_cons_self .., cq, by omega⟩)

/-- A variant of a struct has the fields of the struct. -/
theorem variant_fields {sd decl : StructDecl} {k : Nat} (h : sd.variant k = some decl) : decl.fields = sd.fields := by
  unfold StructDecl.variant at h
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl

/-- In an accepted program each type names each of its fields once, as
`PartsLinked.moved` and `PartsLinked.assigned` require. -/
theorem accepted_fields_distinct {prog : Program} (ok : checkProgram prog = .ok ())
    (named : ∀ sd ∈ prog.structs, sd.name.endsWith "}" = false) (t : Ty) :
    (fieldNames prog t).Nodup := by
  have own {sd : StructDecl} (mem : sd ∈ prog.structs) : (sd.fields.map (·.1)).Nodup :=
    (StructsAccepted.accepted_struct ok (named _ mem) mem).2.1
  cases t with
  | struct s =>
    cases found : dataStruct prog s with
    | none => simp [fieldNames, found]
    | some sd =>
      simp only [fieldNames, found, Option.elim]
      unfold dataStruct at found
      cases declared : findStruct prog s with
      | none =>
        simp only [declared, HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.map_eq_some_iff] at found
        obtain ⟨r, -, rfl⟩ := found
        simp only [RangeType.decl, RangeType.fields]
        split <;> simp
      | some decl =>
        simp only [declared, HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at found
        subst found
        simp only [findStruct] at declared
        split at declared
        · next first => cases declared; exact own (List.mem_of_find?_eq_some first)
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at declared
          obtain ⟨k, _, base, first, selected⟩ := declared
          rw [variant_fields selected]
          exact own (List.mem_of_find?_eq_some first)
  | _ => simp [fieldNames]

end MojoGrimoire.Check
