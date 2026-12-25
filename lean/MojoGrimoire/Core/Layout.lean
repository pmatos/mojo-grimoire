import MojoGrimoire.Core.Quick.Names

/-!
Byte layout on the reference target (#1218). A completed layout includes
its tail padding. The end of the last field of a struct still being laid
out does not. This distinction lets consecutive byte fields share a word
without letting an outer struct reuse the padding of an inner one.
-/

namespace MojoGrimoire.Core

/-- An alignment is a power of two of bytes, given by its exponent. -/
structure Alignment where
  exponent : Nat
  deriving DecidableEq, Repr

namespace Alignment

/-- The distance between successive aligned offsets, in bytes. -/
def bytes (a : Alignment) : Nat := 2 ^ a.exponent

/-- The alignment of a value that may start anywhere. -/
def byte : Alignment := ⟨0⟩

/-- The alignment of a machine word, eight bytes. -/
def word : Alignment := ⟨3⟩

/-- The greater of two alignments. An offset that it accepts is accepted
by both. -/
def sup (a b : Alignment) : Alignment := ⟨max a.exponent b.exponent⟩

theorem bytes_pos (a : Alignment) : 0 < a.bytes := Nat.two_pow_pos _

theorem bytes_sup (a b : Alignment) : (a.sup b).bytes = max a.bytes b.bytes := by
  simp only [bytes, sup]
  rcases Nat.le_total a.exponent b.exponent with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.pow_le_pow_right (by decide) h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (Nat.pow_le_pow_right (by decide) h)]

/-- An offset aligned for the greater of two alignments is aligned for each. -/
theorem of_sup {a b : Alignment} {n : Nat} (h : n % (a.sup b).bytes = 0) :
    n % a.bytes = 0 ∧ n % b.bytes = 0 := by
  have both (c : Alignment) (le : c.exponent ≤ (a.sup b).exponent) : n % c.bytes = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 le) (Nat.dvd_of_mod_eq_zero h))
  exact ⟨both a (Nat.le_max_left _ _), both b (Nat.le_max_right _ _)⟩

/-- The first offset at or beyond `n` that meets this alignment. -/
def roundUp (a : Alignment) (n : Nat) : Nat := (n + (a.bytes - 1)) / a.bytes * a.bytes

/-- The padding is sufficient, and no smaller padding suffices. -/
theorem roundUp_least (a : Alignment) (n : Nat) :
    n ≤ a.roundUp n ∧ a.roundUp n % a.bytes = 0 ∧
    ∀ k, n ≤ k → k % a.bytes = 0 → a.roundUp n ≤ k := by
  have pos := a.bytes_pos
  refine ⟨?_, Nat.mul_mod_left _ _, fun k le aligned => ?_⟩
  · have split := Nat.div_add_mod (n + (a.bytes - 1)) a.bytes
    have small := Nat.mod_lt (n + (a.bytes - 1)) pos
    rw [Nat.mul_comm] at split
    unfold roundUp
    omega
  · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero aligned
    unfold roundUp
    rw [Nat.mul_comm a.bytes q]
    apply Nat.mul_le_mul_right
    rw [Nat.mul_comm] at le
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
    omega

end Alignment

/-- The stride and alignment of a complete value. A stride of zero
still carries its alignment. -/
structure Layout where
  size : Nat
  alignment : Alignment
  aligned : size % alignment.bytes = 0

namespace Layout

/-- The layout of a number of `2 ^ k` bytes, which is its own alignment. -/
def number (k : Nat) : Layout := ⟨2 ^ k, ⟨k⟩, Nat.mod_self _⟩

/-- The layout of an `Int`. -/
def int : Layout := number 3

/-- The layout of a `Bool`, including in an array. -/
def bool : Layout := number 0

/-- A pointer, and what is no more than one, takes one word: a thin
function, an `ArcPointer` and an `OwnedPointer`. -/
def pointer : Layout := number 3

/-- A view of a text or of the elements of a list: where they start, and
how many there are. -/
def view : Layout := ⟨16, .word, rfl⟩

/-- A `String` occupies three aligned words regardless of its UTF-8 length. -/
def string : Layout := ⟨24, .word, rfl⟩

/-- A `Dict` or a `Set`: eight words, whatever its entries are, which lie elsewhere. -/
def table : Layout := ⟨64, .word, rfl⟩

/-- An `Error`: five words. -/
def error : Layout := ⟨40, .word, rfl⟩

/-- The layout of a list header, independent of the allocation it owns. -/
def list : Layout := ⟨24, .word, rfl⟩

/-- An array repeats the element stride and inherits its alignment
even when the count is zero. -/
def array (element : Layout) (count : Nat) : Layout :=
  ⟨count * element.size, element.alignment, by
    rw [Nat.mul_mod, element.aligned, Nat.mul_zero, Nat.zero_mod]⟩

/-- A vector of `count` lanes, a power of two, lies at a multiple of its own size, unlike an array. -/
def vector (lane : Layout) (count : Nat) : Layout :=
  let a : Alignment := ⟨(count * lane.size).log2⟩
  ⟨a.roundUp (count * lane.size), a, (a.roundUp_least _).2.1⟩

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
  | f :: fs => f.alignment.sup (fieldAlignment fs)

/-- Each new field contributes its alignment to the maximum. -/
theorem fieldAlignment_cons (f : Layout) (fs : List Layout) :
    (fieldAlignment (f :: fs)).bytes = max f.alignment.bytes (fieldAlignment fs).bytes :=
  Alignment.bytes_sup _ _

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

/-- The layout `l` with an alignment of at least `a`, padded to it. -/
def raised (l : Layout) (a : Alignment) : Layout :=
  let b := l.alignment.sup a
  ⟨b.roundUp l.size, b, (b.roundUp_least l.size).2.1⟩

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
    obtain ⟨head, tail⟩ := Alignment.of_sup aligned
    rcases List.mem_cons.mp mem with rfl | rest
    · exact head
    · exact ih rest tail

/-- The layout of an optional value: what it holds, then a flag of one
byte. When `spare` holds, a value of that type leaves a pattern of its
bytes unused, which stands for no value, and there is no flag. -/
def optional (held : Layout) (spare : Bool) : Layout :=
  if spare then held else aggregate [held, bool]

/-- The layout of a value of one of several types, `held`: room for the largest, at the greatest
alignment, then one byte that says which type it is. -/
def variant (held : List Layout) : Layout :=
  let a := fieldAlignment held
  let n := held.foldl (fun n l => max n l.size) 0
  aggregate [⟨a.roundUp n, a, (a.roundUp_least n).2.1⟩, bool]

/-- What an optional value holds starts where the optional value does, and
fits in it. -/
theorem optional_fits (held : Layout) (spare : Bool) :
    fieldOffset [] held = 0 ∧ held.size ≤ (optional held spare).size := by
  have start : fieldOffset [] held = 0 := by
    have least := (held.alignment.roundUp_least 0).2.2 0 (Nat.le_refl _) (Nat.zero_mod _)
    exact Nat.le_zero.mp least
  refine ⟨start, ?_⟩
  cases spare
  · have fits := (field_fits [] [bool] held).2
    rw [start, Nat.zero_add] at fits
    exact fits
  · exact Nat.le_refl _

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
