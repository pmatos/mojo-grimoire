import MojoGrimoireProofs.Check.PartsLinked

/-!
The end check after a join. When the record of a variable after the join
of two branches may end, `cannotEnd` being false, the record of each
branch may end too, provided that branch's record has the invariant
`PartsLinked`. The same holds after a loop, for the record its body
leaves, when the uninitialized parts that the loop keeps cover those of
the body, as the check of a loop requires.

The general fact is `cannotEnd_widens`: a record that has the invariant
and may not end gives a record that may not end to every record that
widens it (`Widens`), one whose parts are at or above its own and whose
sets are larger, provided that the wider record moved out nothing at depth
`start` or above. Such a move cuts a deeper one off from an earlier touch and
from what the rest of the variable holds, so on one branch alone it may let the
joined record end where the other branch's may not. The test of a part
uninitialized and a different part that may hold a value is not monotone:
the wider record may fold the two into one ancestor, or hold all of it.
There the invariant gives a piece or a move between the ancestor and the
two parts, and the wider record fails the test of a piece, or the test of
a field moved out, or the test of a pair of parts deeper down.

The later users are the drops proof of #34 step 5 (`34-5d-drops`), and
#35 step 3, which need that the record at the last use of a variable in a
branch may end when the record that the end check sees after the join
may.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The record `w` widens the record `v`: each uninitialized part and each
part that may hold a value of `v` has one of `w` at or above it, and `w`
has each part moved out, touched part and piece of `v`. -/
structure Widens (v w : VarState) : Prop where
  uninit : ∀ u ∈ v.uninit, ∃ u' ∈ w.uninit, u' <+: u
  moved : ∀ m ∈ v.moved, m ∈ w.moved
  held : ∀ h ∈ v.held, ∃ h' ∈ w.held, h' <+: h
  touched : ∀ c ∈ v.touched, c ∈ w.touched
  pieces : ∀ p ∈ v.pieces, p ∈ w.pieces

/-- `partsWithin` is empty exactly when the part is initialized. -/
theorem partsWithin_eq_nil_iff {q : Path} {hs : List Path} :
    partsWithin q hs = [] ↔ initialized hs q = true := by
  rw [← Bool.not_eq_false, initialized_eq_false_iff]
  unfold partsWithin below
  split
  · rename_i up
    obtain ⟨h, mem, pre⟩ := List.any_eq_true.mp up
    simp only [List.cons_ne_nil, false_iff, Classical.not_not]
    exact ⟨h, mem, Or.inl (List.isPrefixOf_iff_prefix.mp pre)⟩
  · rename_i up
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.and_eq_true,
      List.isPrefixOf_iff_prefix, bne_iff_ne, ne_eq, not_and, Classical.not_not, not_exists]
    simp only [List.any_eq_true, List.isPrefixOf_iff_prefix, not_exists, not_and] at up
    constructor
    · intro below h mem rel
      rcases rel with pre | pre
      · exact up h mem pre
      · exact up h mem (below h mem pre ▸ List.prefix_refl _)
    · intro none h mem pre
      exact absurd (Or.inr pre) (none h mem)

/-- The tests of `partlyBuilt`, as propositions: a pair of an
uninitialized part and a different part that may hold a value, or a piece
under an uninitialized part that meets a part that may hold a value. -/
theorem partlyBuilt_eq_true_iff (prog : Program) (t : Ty) (us hs ps : List Path) (start : Nat) :
    partlyBuilt prog t us hs ps start = true ↔
      (∃ u ∈ us, start ≤ u.length ∧ ∃ h ∈ hs,
        initialized [u.take start] (h.take start) = false ∧ u.drop start ≠ h.drop start ∧
        (¬ u.drop start <+: h.drop start ∨ holdsAll prog t hs u = false)) ∨
      (∃ p ∈ ps, start ≤ p.length ∧ (∃ u ∈ us, u <+: p) ∧ initialized hs p = false) := by
  simp [partlyBuilt, List.isPrefixOf_iff_prefix, isPrefixOf_eq_false_iff, and_assoc]

/-- The tests of `cannotEnd`, as propositions: a part at depth `start`
rebuilt, a deeper part moved out while a part that counts for it may hold a
value, at depth 0 the root moved out and rebuilt while a part may hold a
value, a deeper part moved out of a touched part with no other move between
them, or a value partly built. -/
theorem cannotEnd_eq_true_iff (prog : Program) (t : Ty) (us ms hs ts ps : List Path) (start : Nat) :
    cannotEnd prog t us ms hs ts ps start = true ↔
      (start ≠ 0 ∧ ∃ q ∈ ms, q.length = start ∧ q ∈ ps ∧ initialized hs q = false) ∨
      (∃ m ∈ ms, start < m.length ∧ ∃ h ∈ hs, start = 0 ∨ m.take start ∉ ms ∨ h.take start = m.take start) ∨
      ([] ∈ ms ∧ start = 0 ∧ [] ∈ ps ∧ hs ≠ []) ∨
      (∃ c ∈ ts, ∃ m ∈ ms, start < m.length ∧ c <+: m ∧ ∀ x ∈ ms, c <+: x → x <+: m → x = m) ∨
      partlyBuilt prog t us hs ps start = true := by
  have deep : ∀ m : Path, (m ≠ [] ∧ (start = 0 ∨ start < m.length)) ↔ start < m.length := by
    intro m; cases m <;> simp; omega
  simp [cannotEnd, List.isPrefixOf_iff_prefix, partsWithin_eq_nil_iff, deep, and_assoc, or_assoc]

/-- A part not initialized in a list is not initialized in a list with a
part at or above each of its parts. -/
theorem initialized_widens {hs hs' : List Path} {q : Path} (meets : initialized hs q = false)
    (cover : ∀ h ∈ hs, ∃ h' ∈ hs', h' <+: h) : initialized hs' q = false := by
  obtain ⟨h, mem, rel⟩ := initialized_eq_false_iff.mp meets
  obtain ⟨h', mem', up⟩ := cover h mem
  refine initialized_eq_false_iff.mpr ⟨h', mem', ?_⟩
  rcases rel with pre | pre
  · exact Or.inl (up.trans pre)
  · exact List.prefix_or_prefix_of_prefix up pre

/-- The first `n` steps of a path with a prefix at least `n` long are
those of the prefix. -/
theorem take_of_prefix {a b : Path} {n : Nat} (pre : a <+: b) (len : n ≤ a.length) :
    a.take n = b.take n := by
  obtain ⟨r, rfl⟩ := pre
  rw [List.take_append_of_le_length len]

/-- Taking the first `n` steps keeps a prefix a prefix. -/
theorem take_prefix_take {a b : Path} (n : Nat) (pre : a <+: b) : a.take n <+: b.take n := by
  obtain ⟨r, rfl⟩ := pre
  rw [List.take_append]
  exact List.prefix_append _ _

/-- Dropping the first `n` steps of a prefix at least `n` long keeps it a
prefix. -/
theorem drop_prefix_drop {a b : Path} (n : Nat) (pre : a <+: b) : a.drop n <+: b.drop n := by
  obtain ⟨r, rfl⟩ := pre
  by_cases len : n ≤ a.length
  · rw [List.drop_append_of_le_length len]
    exact List.prefix_append _ _
  · rw [List.drop_eq_nil_of_le (by omega)]
    exact List.nil_prefix

/-- When every move is below depth `start`, no first `start` steps of a path were moved out. -/
theorem take_uncut {ms : List Path} {start : Nat} (uncut : ∀ m ∈ ms, start < m.length) (m : Path) :
    m.take start ∉ ms := fun mem => by
  have := uncut _ mem
  simp only [List.length_take] at this
  omega

/-- Of the moves at or below a part, on the way to one of them, one is the first. -/
theorem first_move {ms : List Path} {c : Path} : ∀ {m : Path}, m ∈ ms → c <+: m →
    ∃ x ∈ ms, c <+: x ∧ ∀ y ∈ ms, c <+: y → y <+: x → y = x := by
  suffices ∀ n (m : Path), m.length = n → m ∈ ms → c <+: m →
      ∃ x ∈ ms, c <+: x ∧ ∀ y ∈ ms, c <+: y → y <+: x → y = x from fun {m} mem pre => this _ m rfl mem pre
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m len mem pre
    by_cases first : ∀ y ∈ ms, c <+: y → y <+: m → y = m
    · exact ⟨m, mem, pre, first⟩
    · simp only [Classical.not_forall] at first
      obtain ⟨y, my, cy, ym, ne⟩ := first
      exact ih y.length (len ▸ Nat.lt_of_le_of_ne ym.length_le fun eq => ne (ym.eq_of_length eq)) y rfl my cy

/-- The pair test with a witness: a piece or a move at a part `c` at or
below depth `start`, on the way to `u` and in line with `h`, past which `u`
and `h` part ways. -/
theorem cannotEnd_widens_at {prog : Program} {start : Nat} {v w : VarState} (widens : Widens v w)
    {u h c : Path} (mu : u ∈ v.uninit) (mh : h ∈ v.held)
    (uncut : ∀ m ∈ w.moved, start < m.length)
    (order : h.take start <+: u.take start) (len : start ≤ c.length)
    (wit : c ∈ v.pieces ∨ ∃ m ∈ v.moved, start < m.length) (cu : c <+: u) (ch : c <+: h ∨ h <+: c)
    (beyond : ∀ x, c <+: x → c ≠ x → x <+: u → ¬ x <+: h) :
    cannotEnd prog v.ty w.uninit w.moved w.held w.touched w.pieces start = true := by
  obtain ⟨u0, mu0, u0u⟩ := widens.uninit u mu
  obtain ⟨h0, mh0, h0h⟩ := widens.held h mh
  rw [cannotEnd_eq_true_iff]
  rcases wit with piece | ⟨m, mm, deep⟩
  case inr =>
    exact Or.inr (Or.inl ⟨m, widens.moved m mm, deep, h0, mh0, Or.inr (Or.inl (take_uncut uncut m))⟩)
  refine Or.inr (Or.inr (Or.inr (Or.inr ((partlyBuilt_eq_true_iff ..).mpr ?_))))
  have meets : initialized w.held c = false := by
    refine initialized_eq_false_iff.mpr ⟨h0, mh0, ?_⟩
    rcases ch with ch | ch
    · exact List.prefix_or_prefix_of_prefix h0h ch
    · exact Or.inl (h0h.trans ch)
  by_cases u0c : u0 <+: c
  · exact Or.inr ⟨c, widens.pieces c piece, len, ⟨u0, mu0, u0c⟩, meets⟩
  have cu0 : c <+: u0 := (List.prefix_or_prefix_of_prefix cu u0u).resolve_right u0c
  have ne : c ≠ u0 := fun eq => u0c (eq ▸ List.prefix_refl _)
  have longer : c.length < u0.length :=
    Nat.lt_of_le_of_ne cu0.length_le fun eq => ne (cu0.eq_of_length eq)
  have off := beyond u0 cu0 ne u0u
  have notPre : ¬ u0.drop start <+: h0.drop start := by
    intro pre
    by_cases enough : start ≤ h0.length
    · have := h0h.length_le
      have := u0u.length_le
      have same : h0.take start = u0.take start := by
        rw [take_of_prefix h0h enough, take_of_prefix u0u (by omega)]
        exact order.eq_of_length (by simp; omega)
      have whole : u0 <+: h0 := by
        rw [← List.take_append_drop start u0, ← List.take_append_drop start h0, same]
        exact (List.prefix_append_right_inj _).mpr pre
      exact off (whole.trans h0h)
    · rw [List.drop_eq_nil_of_le (show h0.length ≤ start by omega)] at pre
      have := List.prefix_nil.mp pre
      simp at this
      omega
  refine Or.inl ⟨u0, mu0, by omega, h0, mh0, ?_, fun eq => notPre (eq ▸ List.prefix_refl _),
    Or.inl notPre⟩
  refine initialized_eq_false_iff.mpr ⟨_, List.mem_singleton_self _, Or.inr ?_⟩
  rw [take_of_prefix u0u (by omega)]
  exact (take_prefix_take start h0h).trans order

/-- The pair test of a record that has the invariant passes to every
record that widens it. -/
theorem cannotEnd_widens_pair {prog : Program} {start : Nat} {v w : VarState}
    (linked : PartsLinked prog start v) (widens : Widens v w) (uncut : ∀ m ∈ w.moved, start < m.length) {u h : Path}
    (mu : u ∈ v.uninit) (len : start ≤ u.length) (mh : h ∈ v.held)
    (take : initialized [u.take start] (h.take start) = false) (ne : u.drop start ≠ h.drop start)
    (notWhole : ¬ u.drop start <+: h.drop start ∨ holdsAll prog v.ty v.held u = false) :
    cannotEnd prog v.ty w.uninit w.moved w.held w.touched w.pieces start = true := by
  have order : h.take start <+: u.take start := by
    obtain ⟨x, mx, rel⟩ := initialized_eq_false_iff.mp take
    rw [List.mem_singleton.mp mx] at rel
    rcases rel with pre | pre
    · rw [pre.eq_of_length_le (by simp; omega)]
      exact List.prefix_refl _
    · exact pre
  have moves {c : Path} : (c ∈ v.pieces ∨ ∃ m ∈ v.moved, c <+: m ∧ m <+: u ∧ start < m.length) →
      c ∈ v.pieces ∨ ∃ m ∈ v.moved, start < m.length := by
    rintro (piece | ⟨m, mm, _, _, deep⟩)
    · exact Or.inl piece
    · exact Or.inr ⟨m, mm, deep⟩
  by_cases hu : h <+: u
  · have shorter : h.length < u.length := Nat.lt_of_le_of_ne hu.length_le fun eq => by
      rw [hu.eq_of_length eq] at ne; exact ne rfl
    have deep : start < u.length := by
      apply Nat.lt_of_not_le
      intro le
      apply ne
      rw [List.drop_eq_nil_of_le le, List.drop_eq_nil_of_le (by omega)]
    have cDeep : (u.take (max start h.length)).length = max start h.length := by simp; omega
    refine cannotEnd_widens_at (c := u.take (max start h.length)) widens mu mh uncut order (by omega)
      (moves (linked.uninitSplit u mu _ (List.take_prefix _ _)
        (fun eq => by have := congrArg List.length eq; omega) (by omega)))
      (List.take_prefix _ _) (Or.inr ?_) ?_
    · rw [List.prefix_iff_eq_take, List.take_take, Nat.min_eq_left (Nat.le_max_right _ _)]
      exact List.prefix_iff_eq_take.mp hu
    · intro x cx cne _ xh
      have := xh.length_le
      have := Nat.lt_of_le_of_ne cx.length_le fun eq => cne (cx.eq_of_length eq)
      omega
  by_cases uh : u <+: h
  · have ne' : u ≠ h := fun eq => ne (eq ▸ rfl)
    rcases linked.heldSplit h mh u uh ne' len with piece | ⟨m, mm, _, deep⟩ | all
    · exact cannotEnd_widens_at widens mu mh uncut order len (Or.inl piece) (List.prefix_refl _)
        (Or.inl uh) fun x ux une xu => absurd (ux.eq_of_length_le xu.length_le) une
    · exact cannotEnd_widens_at widens mu mh uncut order len (Or.inr ⟨m, mm, deep⟩) (List.prefix_refl _)
        (Or.inl uh) fun x ux une xu => absurd (ux.eq_of_length_le xu.length_le) une
    · rcases notWhole with notPre | none
      · exact absurd (drop_prefix_drop start uh) notPre
      · rw [all] at none; cases none
  obtain ⟨c, f, g, ru, rh, fg, rfl, rfl⟩ := apart_split uh hu
  have cDeep : start ≤ c.length := by
    apply Nat.le_of_not_lt
    intro short
    have := take_of_prefix (n := c.length + 1) order (by simp; omega)
    simp [List.take_take, List.take_append, Nat.min_eq_left (show c.length + 1 ≤ start by omega)] at this
    have one : min (c.length + 1 - min start c.length) (start - c.length) = 1 := by omega
    rw [one] at this
    simp at this
    exact fg this.symm
  refine cannotEnd_widens_at widens mu mh uncut order cDeep
    (moves (linked.uninitSplit _ mu c (List.prefix_append _ _) (fun eq => by
      have := congrArg List.length eq; simp at this) cDeep))
    (List.prefix_append _ _) (Or.inl (List.prefix_append _ _)) ?_
  intro x cx ne' xu xh
  obtain ⟨r, rfl⟩ := cx
  cases r with
  | nil => exact ne' (List.append_nil _).symm
  | cons y r =>
    have yf := (List.prefix_append_right_inj c).mp xu
    have yg := (List.prefix_append_right_inj c).mp xh
    simp only [List.cons_prefix_cons] at yf yg
    exact fg (yf.1.symm.trans yg.1)

/-- A record that has the invariant and may not end gives a record that may
not end to each record that widens it and moved out nothing at depth `start` or above. -/
theorem cannotEnd_widens {prog : Program} {start : Nat} {v w : VarState}
    (linked : PartsLinked prog start v) (widens : Widens v w) (uncut : ∀ m ∈ w.moved, start < m.length)
    (bad : cannotEnd prog v.ty v.uninit v.moved v.held v.touched v.pieces start = true) :
    cannotEnd prog v.ty w.uninit w.moved w.held w.touched w.pieces start = true := by
  rw [cannotEnd_eq_true_iff] at bad
  rcases bad with ⟨s0, q, mq, len, mp, meets⟩ | ⟨m, mm, deep, h, mh, _⟩ | ⟨mn, _⟩ | ⟨c, mc, m, mm, _, pre, _⟩ | built
  · exact (cannotEnd_eq_true_iff ..).mpr
      (Or.inl ⟨s0, q, widens.moved q mq, len, widens.pieces q mp, initialized_widens meets widens.held⟩)
  · obtain ⟨h', mh', _⟩ := widens.held h mh
    exact (cannotEnd_eq_true_iff ..).mpr
      (Or.inr (Or.inl ⟨m, widens.moved m mm, deep, h', mh', Or.inr (Or.inl (take_uncut uncut m))⟩))
  · exact absurd (uncut _ (widens.moved _ mn)) (Nat.not_lt_zero _)
  · obtain ⟨x, mx, cx, first⟩ := first_move (widens.moved m mm) pre
    exact (cannotEnd_eq_true_iff ..).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, widens.touched c mc, x, mx, uncut x mx, cx, first⟩))))
  · rw [partlyBuilt_eq_true_iff] at built
    rcases built with ⟨u, mu, len, h, mh, take, ne, notWhole⟩ | ⟨p, mp, len, ⟨u, mu, up⟩, meets⟩
    · exact cannotEnd_widens_pair linked widens uncut mu len mh take ne notWhole
    · obtain ⟨u', mu', up'⟩ := widens.uninit u mu
      exact (cannotEnd_eq_true_iff ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr ((partlyBuilt_eq_true_iff ..).mpr
        (Or.inr ⟨p, widens.pieces p mp, len, ⟨u', mu', up'.trans up⟩,
          initialized_widens meets widens.held⟩))))))

end MojoGrimoire.Check
