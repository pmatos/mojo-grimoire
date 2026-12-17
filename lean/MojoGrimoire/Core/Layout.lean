import MojoGrimoire.Core.Types

/-!
Byte layout on the reference target (#1218). A completed layout includes
its tail padding. The end of the last field of a struct still being laid
out does not. This distinction lets consecutive byte fields share a word
without letting an outer struct reuse the padding of an inner one.
-/

namespace MojoGrimoire.Core

/-- The two alignments of the types in the subset. -/
inductive Alignment where
  | byte
  | word

/-- The distance between successive aligned offsets, in bytes. -/
def Alignment.bytes : Alignment → Nat
  | .byte => 1
  | .word => 8

/-- The first offset at or beyond `n` that meets this alignment. -/
def Alignment.roundUp (a : Alignment) (n : Nat) : Nat :=
  match a with
  | .byte => n
  | .word => (n + 7) / 8 * 8

/-- The padding is sufficient, and no smaller padding suffices. -/
theorem Alignment.roundUp_least (a : Alignment) (n : Nat) :
    n ≤ a.roundUp n ∧ a.roundUp n % a.bytes = 0 ∧
    ∀ k, n ≤ k → k % a.bytes = 0 → a.roundUp n ≤ k := by
  cases a <;> simp only [roundUp, bytes] <;> refine ⟨by omega, by omega, ?_⟩ <;>
    intro k _ _ <;> omega

/-- The stride and alignment of a complete value. A stride of zero
still carries its alignment. -/
structure Layout where
  size : Nat
  alignment : Alignment
  aligned : size % alignment.bytes = 0

namespace Layout

/-- The layout of an `Int`. -/
def int : Layout := ⟨8, .word, rfl⟩

/-- The layout of a `Bool`, including in an array. -/
def bool : Layout := ⟨1, .byte, rfl⟩

/-- A `String` occupies three aligned words regardless of its UTF-8 length. -/
def string : Layout := ⟨24, .word, rfl⟩

/-- The layout of a list header, independent of the allocation it owns. -/
def list : Layout := ⟨24, .word, rfl⟩

/-- An array repeats the element stride and inherits its alignment
even when the count is zero. -/
def array (element : Layout) (count : Nat) : Layout :=
  ⟨count * element.size, element.alignment, by
    rw [Nat.mul_mod, element.aligned, Nat.mul_zero, Nat.zero_mod]⟩

/-- Every array element starts at an aligned offset and fits in the array. -/
theorem array_element (element : Layout) {i count : Nat} (inside : i < count) :
    (i * element.size) % element.alignment.bytes = 0 ∧
    i * element.size + element.size ≤ (array element count).size := by
  refine ⟨(array element i).aligned, ?_⟩
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ inside

/-- The alignment of the fields taken together, starting at one byte
for the empty struct. -/
def fieldAlignment : List Layout → Alignment
  | [] => .byte
  | f :: fs => match f.alignment with
    | .word => .word
    | .byte => fieldAlignment fs

/-- Each new field contributes its alignment to the maximum. -/
theorem fieldAlignment_cons (f : Layout) (fs : List Layout) :
    (fieldAlignment (f :: fs)).bytes = max f.alignment.bytes (fieldAlignment fs).bytes := by
  simp only [fieldAlignment]
  cases f.alignment <;> cases fieldAlignment fs <;> rfl

/-- The offset just after the fields, before any tail padding. -/
def endOf (start : Nat) : List Layout → Nat
  | [] => start
  | f :: fs => endOf (f.alignment.roundUp start + f.size) fs

/-- Laying out consecutive groups of fields keeps the end of the
first as the starting offset for the second. -/
theorem endOf_append (start : Nat) (xs ys : List Layout) :
    endOf start (xs ++ ys) = endOf (endOf start xs) ys := by
  induction xs generalizing start with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- No sequence of fields ends before it starts. -/
theorem le_endOf (start : Nat) (fs : List Layout) : start ≤ endOf start fs := by
  induction fs generalizing start with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    exact Nat.le_trans (Nat.le_trans (f.alignment.roundUp_least start).1 (Nat.le_add_right _ _)) (ih _)

/-- The offset of `field` following the fields `before`. -/
def fieldOffset (before : List Layout) (field : Layout) : Nat :=
  field.alignment.roundUp (endOf 0 before)

/-- Even with intervening fields, the next field begins at or after
the previous one's end. -/
theorem disjoint (before between : List Layout) (first second : Layout) :
    fieldOffset before first + first.size ≤ fieldOffset (before ++ first :: between) second := by
  unfold fieldOffset
  rw [endOf_append, endOf]
  exact Nat.le_trans (le_endOf _ _) (second.alignment.roundUp_least _).1

/-- A struct is padded to the alignment of its fields as a whole. -/
def aggregate (fields : List Layout) : Layout :=
  let a := fieldAlignment fields
  let n := endOf 0 fields
  ⟨a.roundUp n, a, (a.roundUp_least n).2.1⟩

/-- Each field starts at an aligned offset and fits in the struct. -/
theorem field_fits (before after : List Layout) (field : Layout) :
    fieldOffset before field % field.alignment.bytes = 0 ∧
    fieldOffset before field + field.size ≤ (aggregate (before ++ field :: after)).size := by
  refine ⟨(field.alignment.roundUp_least _).2.1, ?_⟩
  apply Nat.le_trans _ ((fieldAlignment _).roundUp_least (endOf 0 (before ++ field :: after))).1
  rw [endOf_append, endOf]
  exact le_endOf _ _

/-- The completed stride adds only the padding needed to align the
start of the next struct. -/
theorem aggregate_least (fields : List Layout) (stride : Nat)
    (room : endOf 0 fields ≤ stride) (aligned : stride % (fieldAlignment fields).bytes = 0) :
    (aggregate fields).size ≤ stride :=
  ((fieldAlignment fields).roundUp_least _).2.2 stride room aligned

/-- An offset aligned for the whole struct is aligned for every field. -/
theorem aligned_for_field {fields : List Layout} {field : Layout} (mem : field ∈ fields)
    {start : Nat} (aligned : start % (fieldAlignment fields).bytes = 0) :
    start % field.alignment.bytes = 0 := by
  induction fields with
  | nil => cases mem
  | cons f fs ih =>
    rw [fieldAlignment_cons] at aligned
    have both (a b : Alignment) (h : start % max a.bytes b.bytes = 0) :
        start % a.bytes = 0 ∧ start % b.bytes = 0 := by
      cases a <;> cases b <;> simp [Alignment.bytes] at h ⊢ <;> omega
    obtain ⟨head, tail⟩ := both f.alignment (fieldAlignment fs) aligned
    rcases List.mem_cons.mp mem with rfl | rest
    · exact head
    · exact ih rest tail

/-- Every occurrence of a field in an array of structs is aligned,
including in elements after the first. -/
theorem array_field_aligned (before after : List Layout) (field : Layout) (i : Nat) :
    (i * (aggregate (before ++ field :: after)).size + fieldOffset before field) %
      field.alignment.bytes = 0 := by
  have start : (i * (aggregate (before ++ field :: after)).size) %
      (fieldAlignment (before ++ field :: after)).bytes = 0 :=
    (array (aggregate (before ++ field :: after)) i).aligned
  have mem : field ∈ before ++ field :: after := by simp
  rw [Nat.add_mod, aligned_for_field mem start, (field_fits before after field).1]
  exact Nat.zero_mod _

/-- Bytes occupied by the live elements of a list as a signed Mojo
`Int`, excluding its header and spare capacity. -/
def occupiedBytes (element : Layout) (length : Nat) : Int :=
  wrap ↑(length * element.size)

/-- When the product fits, the byte count is exactly the size of the
array of the same elements. -/
theorem occupiedBytes_eq (element : Layout) (length : Nat)
    (fits : length * element.size < 2 ^ 63) :
    element.occupiedBytes length = ↑(element.array length).size := by
  simp only [occupiedBytes, array, wrap]
  omega

end Layout
end MojoGrimoire.Core
