import MojoGrimoire.Check.HoldsAll
import MojoGrimoire.Check.PartLists

/-!
Facts about splitting a part: `remainder`, which names the parts that
stay behind when a part below is taken out or put in, `initPart`, which
splits the part of a list above a given part into them, and `piecesTo`,
the parts that assigning a part builds from their fields.

The parts that `remainder` gives on the way from `a` down to `q` are, at
each part `c` on the way, the other fields of `c`. They and `q` hold all
of `a`. In a list whose parts are apart, `initPart` keeps the parts apart
from `q`, drops those at or below it, and replaces the one part strictly
above it by the parts on the way.

They serve the invariant of `MojoGrimoire.Check.PartsLinked`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The type of a field, as `remainder` descends to it. -/
theorem partTy_cons (prog : Program) (t : Ty) (f : Name) (c : Path) :
    partTy prog t (f :: c) =
      partTy prog (match fieldOf prog t f with | .ok ft => ft | .error _ => .unknown) c := by
  cases h : fieldOf prog t f <;> simp [partTy, h, partTy_unknown]

/-- The parts that `remainder` gives: on the way down the path, at each
part, each other field of it. -/
theorem mem_remainder {prog : Program} {t : Ty} {rest x : Path} :
    x ∈ remainder prog t rest ↔ ∃ c f r g, rest = c ++ f :: r ∧
      g ∈ fieldNames prog (partTy prog t c) ∧ g ≠ f ∧ x = c ++ [g] := by
  induction rest generalizing t x with
  | nil => simp [remainder]
  | cons f rest ih =>
    simp only [remainder, List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
    constructor
    · rintro (⟨g, ⟨mem, ne⟩, rfl⟩ | ⟨y, mem, rfl⟩)
      · exact ⟨[], f, rest, g, rfl, mem, ne, rfl⟩
      · obtain ⟨c, f', r, g, rfl, field, ne, rfl⟩ := ih.mp mem
        exact ⟨f :: c, f', r, g, rfl, by rw [partTy_cons]; exact field, ne, rfl⟩
    · rintro ⟨c, f', r, g, eq, mem, ne, rfl⟩
      cases c with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        exact Or.inl ⟨g, ⟨mem, ne⟩, rfl⟩
      | cons f'' c =>
        simp only [List.cons_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        rw [partTy_cons] at mem
        exact Or.inr ⟨c ++ [g], ih.mpr ⟨c, f', r, g, rfl, mem, ne, rfl⟩, rfl⟩

/-- A part that `remainder` gives on the way from `a` to `q`, as a path
from the variable. -/
theorem mem_remainder_from {prog : Program} {t : Ty} {a q x : Path} (pre : a <+: q) :
    x ∈ (remainder prog (partTy prog t a) (q.drop a.length)).map (a ++ ·) ↔
      ∃ c f r g, q = c ++ f :: r ∧ a <+: c ∧
        g ∈ fieldNames prog (partTy prog t c) ∧ g ≠ f ∧ x = c ++ [g] := by
  obtain ⟨s, rfl⟩ := pre
  simp only [List.drop_left, List.mem_map, mem_remainder]
  constructor
  · rintro ⟨y, ⟨c, f, r, g, rfl, mem, ne, rfl⟩, rfl⟩
    refine ⟨a ++ c, f, r, g, by simp, List.prefix_append _ _, ?_, ne, by simp⟩
    rwa [partTy_append]
  · rintro ⟨c, f, r, g, eq, ⟨d, rfl⟩, mem, ne, rfl⟩
    rw [List.append_assoc] at eq
    have := List.append_cancel_left eq
    refine ⟨d ++ [g], ⟨d, f, r, g, this, ?_, ne, rfl⟩, by simp⟩
    rwa [partTy_append] at mem

/-- Two parts of a list whose parts are apart, one at or above the other,
are the same. -/
theorem apart_eq {L : List Path} (apart : L.Pairwise Apart) {a b : Path} (ma : a ∈ L) (mb : b ∈ L)
    (pre : a <+: b) : a = b := by
  induction L with
  | nil => cases ma
  | cons x rest ih =>
    rw [List.pairwise_cons] at apart
    rcases List.mem_cons.mp ma with rfl | ma' <;> rcases List.mem_cons.mp mb with rfl | mb'
    · rfl
    · exact absurd pre (apart.1 b mb').1
    · exact absurd pre (apart.1 a ma').2
    · exact ih apart.2 ma' mb'

/-- The parts of `initPart`, in a list whose parts are apart: those apart
from `q`, and the parts on the way to `q` from the part strictly above it. -/
theorem mem_initPart {prog : Program} {L : List Path} {t : Ty} {q x : Path}
    (apart : L.Pairwise Apart) (mem : x ∈ initPart prog L t q) :
    (x ∈ L ∧ Apart x q) ∨ ∃ a ∈ L, a <+: q ∧ a ≠ q ∧ ∃ c f r g, q = c ++ f :: r ∧ a <+: c ∧
      g ∈ fieldNames prog (partTy prog t c) ∧ g ≠ f ∧ x = c ++ [g] := by
  unfold initPart at mem
  simp only at mem
  have kept {y : Path} (my : y ∈ L.filter (!q.isPrefixOf ·)) : y ∈ L ∧ ¬ q <+: y := by
    have := List.mem_filter.mp my
    simp only [Bool.not_eq_true', isPrefixOf_eq_false_iff] at this
    exact this
  have nodup : (L.filter (!q.isPrefixOf ·)).Nodup :=
    (apart.imp fun {a b} (h : Apart a b) (eq : a = b) => h.1 (eq ▸ List.prefix_refl a)).filter _
  split at mem
  · rename_i none
    obtain ⟨mx, below⟩ := kept mem
    refine Or.inl ⟨mx, fun above => ?_, below⟩
    have := List.find?_eq_none.mp none x mem
    simp [List.isPrefixOf_iff_prefix.mpr above] at this
  · rename_i a found
    have ma := List.mem_of_find?_eq_some found
    have up : a <+: q := List.isPrefixOf_iff_prefix.mp (by simpa using List.find?_some found)
    obtain ⟨ma, abelow⟩ := kept ma
    rcases List.mem_append.mp mem with mem | mem
    · have mx := List.mem_of_mem_erase mem
      obtain ⟨mx', below⟩ := kept mx
      refine Or.inl ⟨mx', fun above => ?_, below⟩
      have same : x = a := by
        rcases List.prefix_or_prefix_of_prefix above up with xa | ax
        · exact apart_eq apart mx' ma xa
        · exact (apart_eq apart ma mx' ax).symm
      exact (nodup.mem_erase_iff.mp mem).1 same
    · refine Or.inr ⟨a, ma, up, fun eq => abelow (eq ▸ List.prefix_refl _), ?_⟩
      exact (mem_remainder_from up).mp mem

/-- `initPart` keeps a part apart from `q`. -/
theorem mem_initPart_of_apart {prog : Program} {L : List Path} {t : Ty} {q x : Path}
    (mem : x ∈ L) (off : Apart x q) : x ∈ initPart prog L t q := by
  have kept : x ∈ L.filter (!q.isPrefixOf ·) := by
    simp [List.mem_filter, mem, isPrefixOf_eq_false_iff, off.2]
  unfold initPart
  simp only
  split
  · exact kept
  · rename_i a found
    have up : a <+: q := List.isPrefixOf_iff_prefix.mp (by simpa using List.find?_some found)
    refine List.mem_append_left _ (List.mem_erase_of_ne ?_ |>.mpr kept)
    rintro rfl
    exact off.1 up

/-- `initPart` puts in the parts on the way to `q` from the part of a list,
apart, that is strictly above `q`. -/
theorem mem_initPart_of_split {prog : Program} {L : List Path} {t : Ty} {q a : Path}
    (apart : L.Pairwise Apart) (ma : a ∈ L) (up : a <+: q) (ne : a ≠ q) {c r : Path}
    {f g : Name} (eq : q = c ++ f :: r) (ac : a <+: c)
    (field : g ∈ fieldNames prog (partTy prog t c)) (gf : g ≠ f) :
    c ++ [g] ∈ initPart prog L t q := by
  have kept : a ∈ L.filter (!q.isPrefixOf ·) := by
    simp only [List.mem_filter, ma, Bool.not_eq_true', isPrefixOf_eq_false_iff, true_and]
    exact fun down => ne (up.eq_of_length (Nat.le_antisymm up.length_le down.length_le))
  unfold initPart
  simp only
  split
  · rename_i none
    have := List.find?_eq_none.mp none a kept
    simp [List.isPrefixOf_iff_prefix.mpr up] at this
  · rename_i a' found
    have up' : a' <+: q := List.isPrefixOf_iff_prefix.mp (by simpa using List.find?_some found)
    have ma' := (List.mem_filter.mp (List.mem_of_find?_eq_some found)).1
    have same : a' = a := by
      rcases List.prefix_or_prefix_of_prefix up' up with pre | pre
      · exact apart_eq apart ma' ma pre
      · exact (apart_eq apart ma ma' pre).symm
    subst same
    exact List.mem_append_right _ ((mem_remainder_from up').mpr ⟨c, f, r, g, eq, ac, field, gf, rfl⟩)

/-- A part apart from a part is apart from each part below that one. -/
theorem Apart.below {x a y : Path} (off : Apart x a) (pre : a <+: y) : Apart x y :=
  ⟨fun xy => (List.prefix_or_prefix_of_prefix xy pre).elim off.1 off.2, fun yx => off.2 (pre.trans yx)⟩

/-- The parts that `remainder` gives are apart, in a program whose structs
name each field once. -/
theorem remainder_apart {prog : Program} (distinct : ∀ t, (fieldNames prog t).Nodup) :
    ∀ (t : Ty) (rest : Path), (remainder prog t rest).Pairwise Apart
  | _, [] => List.Pairwise.nil
  | t, f :: rest => by
    simp only [remainder]
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · refine List.pairwise_map.mpr (((distinct t).filter _).imp fun {g g'} ne =>
        ⟨fun pre => ne ?_, fun pre => ne ?_⟩)
      · exact (List.cons_prefix_cons.mp pre).1
      · exact (List.cons_prefix_cons.mp pre).1.symm
    · refine List.pairwise_map.mpr ((remainder_apart distinct _ rest).imp fun off => ⟨?_, ?_⟩)
      · exact fun pre => off.1 ((List.prefix_cons_inj f).mp pre)
      · exact fun pre => off.2 ((List.prefix_cons_inj f).mp pre)
    · intro x mx y my
      simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at mx my
      obtain ⟨g, ⟨_, gf⟩, rfl⟩ := mx
      obtain ⟨z, _, rfl⟩ := my
      exact ⟨fun pre => gf (List.cons_prefix_cons.mp pre).1,
        fun pre => gf (List.cons_prefix_cons.mp pre).1.symm⟩

/-- `initPart` keeps the parts of a list apart, in a program whose structs
name each field once. -/
theorem initPart_apart {prog : Program} (distinct : ∀ t, (fieldNames prog t).Nodup)
    {L : List Path} (apart : L.Pairwise Apart) (t : Ty) (q : Path) :
    (initPart prog L t q).Pairwise Apart := by
  have filtered : (L.filter (!q.isPrefixOf ·)).Pairwise Apart := apart.filter _
  unfold initPart
  simp only
  split
  · exact filtered
  · rename_i a found
    have ma := List.mem_of_find?_eq_some found
    have nodup : (L.filter (!q.isPrefixOf ·)).Nodup :=
      filtered.imp fun {x y} (h : Apart x y) (eq : x = y) => h.1 (eq ▸ List.prefix_refl x)
    refine List.pairwise_append.mpr ⟨filtered.sublist (List.erase_sublist ..), ?_, ?_⟩
    · exact List.pairwise_map.mpr ((remainder_apart distinct _ _).imp fun off =>
        ⟨fun pre => off.1 ((List.prefix_append_right_inj a).mp pre),
          fun pre => off.2 ((List.prefix_append_right_inj a).mp pre)⟩)
    · intro x mx y my
      have ne : x ≠ a := (nodup.mem_erase_iff.mp mx).1
      have mx' := List.mem_of_mem_erase mx
      have off : Apart x a :=
        ⟨fun p => ne (apart_eq filtered mx' ma p), fun p => ne (apart_eq filtered ma mx' p).symm⟩
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp my
      exact off.below (List.prefix_append _ _)

/-- A list holds all of a part `a` above a valid path `q` when it has a
part at or above `q` and one at or above each part on the way. -/
theorem holdsAll_split {prog : Program} {t : Ty} {L : List Path} {a q : Path} (pre : a <+: q)
    (valid : ValidPath prog t q)
    (parts : ∀ (c : Path) (f : Name) (r : Path) (g : Name), q = c ++ f :: r → a <+: c →
      g ∈ fieldNames prog (partTy prog t c) → g ≠ f → ∃ y ∈ L, y <+: c ++ [g])
    (down : ∃ y ∈ L, y <+: q) : holdsAll prog t L a = true := by
  obtain ⟨s, rfl⟩ := pre
  induction s generalizing a with
  | nil =>
    obtain ⟨y, my, up⟩ := down
    exact holdsAll_of_prefix my (by simpa using up)
  | cons f s ih =>
    have field : f ∈ fieldNames prog (partTy prog t a) := valid a f (by simp)
    refine holdsAll_of_fields (List.ne_nil_of_mem field) fun g mem => ?_
    by_cases gf : g = f
    · subst gf
      have eq : a ++ g :: s = a ++ [g] ++ s := by simp
      rw [eq] at valid parts down
      exact ih valid (fun c f' r g' qe ac => parts c f' r g' qe ((List.prefix_append _ _).trans ac)) down
    · obtain ⟨y, my, up⟩ := parts a f s g rfl (List.prefix_refl _) mem gf
      exact holdsAll_of_prefix my up

/-- The pieces that assigning `q` builds from an uninitialized part `u`
above it are the parts from `u` down to the part above `q`. -/
theorem mem_piecesTo {u c q : Path} (uc : u <+: c) (cq : c <+: q) (ne : c ≠ q) :
    c ∈ piecesTo u q := by
  have shorter : c.length < q.length :=
    Nat.lt_of_le_of_ne cq.length_le fun eq => ne (cq.eq_of_length eq)
  have := uc.length_le
  simp only [piecesTo, List.mem_map, List.mem_range]
  refine ⟨c.length - u.length, by omega, ?_⟩
  rw [Nat.add_sub_cancel' this]
  exact (List.prefix_iff_eq_take.mp cq).symm

/-- A part strictly above `q` is among the parts `above` it. -/
theorem mem_above {us : List Path} {u q : Path} (mem : u ∈ us) (up : u <+: q) (ne : u ≠ q) :
    u ∈ above q us := by
  simp [above, mem, List.isPrefixOf_iff_prefix.mpr up, ne]

/-- In a list whose parts are apart, a part that marking `q` uninitialized
leaves at or below `q` is `q`. -/
theorem uninitialize_below {us : List Path} (apart : us.Pairwise Apart) {q x : Path}
    (mem : x ∈ uninitialize us q) (down : q <+: x) : x = q := by
  unfold uninitialize at mem
  split at mem
  · rename_i covered
    obtain ⟨u, mu, up⟩ := List.any_eq_true.mp covered
    have := apart_eq apart mu mem ((List.isPrefixOf_iff_prefix.mp up).trans down)
    subst this
    exact (List.isPrefixOf_iff_prefix.mp up).eq_of_length (Nat.le_antisymm
      (List.isPrefixOf_iff_prefix.mp up).length_le down.length_le)
  · rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    · have := (List.mem_filter.mp mem).2
      simp [List.isPrefixOf_iff_prefix.mpr down] at this

end MojoGrimoire.Check
