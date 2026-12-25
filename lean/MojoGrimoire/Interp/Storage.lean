import MojoGrimoire.Interp.BlockTree

/-!
The elements of a list (`MojoGrimoire.Interp.Value.list`): a sequence
whose length, elements and changes take a time that does not grow with its
length.

`Storage` keeps the elements in a tree of blocks
(`MojoGrimoire.Interp.BlockTree`). Its meaning is the list that `toList` gives,
and each operation has a theorem that says what it does to that list, in
the terms of the operation of the same name on `List`. So a reader of the
rest of the interpreter may take a `Storage` for a list.

It counts its elements that hold no complete value (`holes`), so that
whether a whole list can be read is known without a visit to each element.
It also carries the number of the buffer that the program knows the address
of (`buffer`, #1903), which stays with the elements when the list moves.
-/

namespace MojoGrimoire.Interp

/-- What a value needs to be stored as an element: `settle` gives the form
in which it is stored, and `hole` says whether it lacks a part. -/
class Stored (α : Type) extends Inhabited α where
  settle : α → α
  hole : α → Bool

/-- A sequence of `length` elements, from the position `first` of the tree
`root` of depth `depth`, `holes` of which lack a part. What the tree holds
at any other position has no meaning. `buffer` is 0 where no address of an
element was asked for. -/
structure Storage (α : Type) where
  first : Nat
  length : Nat
  holes : Nat
  depth : Nat
  root : BlockTree α
  buffer : Nat := 0

namespace Storage

open Stored

variable {α : Type} [Stored α]

/-- The sequence of no elements. -/
def empty : Storage α := ⟨0, 0, 0, 0, .empty, 0⟩

instance : Inhabited (Storage α) := ⟨empty⟩

/-- Whether the sequence has no elements. -/
def isEmpty (s : Storage α) : Bool := s.length == 0

/-- The element at `i`, where `i` is before the end. -/
def elem (s : Storage α) (i : Nat) : α := s.root.read s.depth (s.first + i)

instance : GetElem? (Storage α) Nat α (fun s i => i < s.length) where
  getElem s i _ := s.elem i
  getElem? s i := if i < s.length then some (s.elem i) else none

theorem getElem?_eq (s : Storage α) (i : Nat) :
    s[i]? = if i < s.length then some (s.elem i) else none := rfl

/-- The elements before the position `n`, then `rest`. -/
def toListAux (s : Storage α) : Nat → List α → List α
  | 0, rest => rest
  | n + 1, rest => s.toListAux n (s.elem n :: rest)

/-- The elements in order. -/
def toList (s : Storage α) : List α := s.toListAux s.length []

theorem toListAux_eq (s : Storage α) (n : Nat) (rest : List α) :
    s.toListAux n rest = (List.range n).map s.elem ++ rest := by
  induction n generalizing rest with
  | zero => rfl
  | succ n ih => simp [toListAux, ih, List.range_succ]

theorem toList_eq (s : Storage α) : s.toList = (List.range s.length).map s.elem := by
  simp [toList, toListAux_eq]

@[simp] theorem length_toList (s : Storage α) : s.toList.length = s.length := by
  simp [toList_eq]

@[simp] theorem getElem?_toList (s : Storage α) (i : Nat) : s.toList[i]? = s[i]? := by
  rw [toList_eq, getElem?_eq]
  by_cases h : i < s.length <;> simp [h]

@[simp] theorem getElem_toList (s : Storage α) (i : Nat) (h : i < s.toList.length) :
    s.toList[i] = s.elem i := by
  simp [toList_eq]

/-- Two lists of elements are equal when their lengths and their elements
are. -/
theorem toList_ext {s : Storage α} {l : List α} (n : s.length = l.length)
    (h : ∀ i, i < s.length → some (s.elem i) = l[i]?) : s.toList = l := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_toList, getElem?_eq]
  split
  · exact h i ‹_›
  · rw [List.getElem?_eq_none (by omega)]

/-- 1 for an element that lacks a part, and 0 for any other. -/
def missing (v : α) : Nat := if hole v then 1 else 0

/-- The tree of `s` with levels added until it has the position `i` of its
own, and its depth. -/
def reach (s : Storage α) (i : Nat) : Nat × BlockTree α := s.root.grow i (i + 1) s.depth

omit [Stored α] in
theorem lt_reach (s : Storage α) (i : Nat) : i < BlockTree.width (s.reach i).1 :=
  BlockTree.width_grow _ _ _ _ (by omega)

/-- The sequence with `v` at `i`, where `i` is before the end; else the
sequence itself. -/
def set (s : Storage α) (i : Nat) (v : α) : Storage α :=
  if i < s.length then
    let v := settle v
    let j := s.first + i
    let (d, t) := s.reach j
    { s with holes := s.holes - missing (s.elem i) + missing v, depth := d, root := t.set d j v }
  else s

/-- The sequence with `v` after its last element. -/
def push (s : Storage α) (v : α) : Storage α :=
  let v := settle v
  let j := s.first + s.length
  let (d, t) := s.reach j
  { s with length := s.length + 1, holes := s.holes + missing v, depth := d, root := t.set d j v }

/-- The sequence with the elements `n` times `v` after its last one. They
share one block, so that this takes no more time for a greater `n`. -/
def pushMany (s : Storage α) (n : Nat) (v : α) : Storage α :=
  let v := settle v
  let j := s.first + s.length
  let (d, t) := s.reach (j + n)
  { s with
    length := s.length + n, holes := s.holes + n * missing v, depth := d
    root := t.fill (fun d _ => .uniform v d) (fun _ => v) j (j + n) d 0 }

/-- How many of the `n` elements that `f` gives from 0 lack a part. -/
def missingIn (f : Nat → α) : Nat → Nat
  | 0 => 0
  | n + 1 => missingIn f n + missing (f n)

/-- The sequence with `v` in the place of `n` elements from `i` on, if there
are as many; else the sequence itself. They share blocks, as in `pushMany`. -/
def setMany (s : Storage α) (i n : Nat) (v : α) : Storage α :=
  if i + n ≤ s.length then
    let v := settle v
    let j := s.first + i
    let (d, t) := s.reach (j + n)
    { s with
      holes := s.holes - (if s.holes = 0 then 0 else missingIn (fun k => s.elem (i + k)) n) + n * missing v
      depth := d
      root := t.fill (fun d _ => .uniform v d) (fun _ => v) j (j + n) d 0 }
  else s

/-- The sequence with the elements of `vs` after its last one. -/
def append (s : Storage α) (vs : List α) : Storage α :=
  let a := vs.toArray.map settle
  let j := s.first + s.length
  let f := fun i => a[i - j]?.getD default
  let (d, t) := s.reach (j + a.size)
  { s with
    length := s.length + a.size, holes := s.holes + missingIn (fun i => f (j + i)) a.size, depth := d
    root := t.fill (fun d o => .build f d o) f j (j + a.size) d 0 }

/-- The sequence of the elements of `vs`. -/
def ofList (vs : List α) : Storage α := empty.append vs

/-- The elements but the first `n`. -/
def drop (s : Storage α) (n : Nat) : Storage α :=
  let t := { s with first := s.first + n, length := s.length - n }
  { t with holes := if s.holes == 0 then 0 else missingIn t.elem t.length }

/-- The first `n` elements. -/
def take (s : Storage α) (n : Nat) : Storage α :=
  let t := { s with length := min n s.length }
  { t with holes := if s.holes == 0 then 0 else missingIn t.elem t.length }

/-- Runs `act` on each element, in order. -/
def forM {m : Type → Type} [Monad m] (s : Storage α) (act : α → m Unit) : m Unit :=
  s.length.forM fun i _ => act (s.elem i)

/-- `set` and `push` change the position `i` of the tree alone. -/
theorem read_set (s : Storage α) (i j : Nat) (v : α) :
    ((s.reach i).2.set (s.reach i).1 i v).read (s.reach i).1 j =
      if i = j then v else s.root.read s.depth j := by
  have h := lt_reach s i
  have g := BlockTree.read_grow i (i + 1) s.depth s.root j
  unfold reach at h ⊢
  rw [← g]
  simp only [BlockTree.read, BlockTree.get_set]
  by_cases e : i = j
  · subst e; simp [h]
  · simp [e]

theorem toList_set (s : Storage α) (i : Nat) (v : α) :
    (s.set i v).toList = s.toList.set i (settle v) := by
  unfold set
  split
  · refine toList_ext (by simp) fun k hk => ?_
    simp only at hk
    simp only [Storage.elem, read_set, List.getElem?_set, length_toList, getElem?_toList, getElem?_eq, hk]
    by_cases e : i = k
    · simp [e, hk]
    · rw [ite_eq_right (by omega)]; simp [e]
  · rw [List.set_eq_of_length_le (by simp; omega)]

theorem toList_push (s : Storage α) (v : α) : (s.push v).toList = s.toList ++ [settle v] := by
  refine toList_ext (by simp [push]) fun k hk => ?_
  simp only [push] at hk
  simp only [push, Storage.elem, read_set, List.getElem?_append, length_toList, getElem?_toList, getElem?_eq]
  by_cases e : k = s.length
  · simp [e]
  · rw [ite_eq_right (by omega)]; simp [show k < s.length by omega]

/-- `pushMany`, `setMany` and `append` change the `n` positions from `lo` on
alone. -/
theorem read_fill (s : Storage α) (whole : Nat → Nat → BlockTree α) (f : Nat → α) (lo n k : Nat)
    (hw : ∀ d o i, i < BlockTree.width d → (whole d o).get d i = f (o + i)) :
    ((s.reach (lo + n)).2.fill whole f lo (lo + n) (s.reach (lo + n)).1 0).read (s.reach (lo + n)).1 k =
      if lo ≤ k ∧ k < lo + n then f k else s.root.read s.depth k := by
  have h := lt_reach s (lo + n)
  have g := BlockTree.read_grow (lo + n) (lo + n + 1) s.depth s.root k
  unfold reach at h ⊢
  rw [← g]
  simp only [BlockTree.read]
  split
  · rw [BlockTree.get_fill _ _ _ _ hw _ _ _ _ ‹_›, Nat.zero_add]
  · rw [ite_eq_right (by omega)]

theorem toList_pushMany (s : Storage α) (n : Nat) (v : α) :
    (s.pushMany n v).toList = s.toList ++ List.replicate n (settle v) := by
  refine toList_ext (by simp [pushMany]) fun k hk => ?_
  simp only [pushMany] at hk
  simp only [pushMany, Storage.elem]
  rw [read_fill _ _ _ _ _ _ (fun d _ i h => BlockTree.get_uniform _ d i h)]
  simp only [List.getElem?_append, length_toList, getElem?_toList, getElem?_eq, Storage.elem]
  by_cases e : k < s.length
  · rw [ite_eq_right (by omega)]; simp [e]
  · rw [ite_eq_left (by omega)]; simp [e, List.getElem?_replicate]; omega

theorem toList_setMany (s : Storage α) (i n : Nat) (v : α) (h : i + n ≤ s.length) :
    (s.setMany i n v).toList = s.toList.take i ++ List.replicate n (settle v) ++ s.toList.drop (i + n) := by
  simp only [setMany, h, ite_true]
  refine toList_ext (by simp; omega) fun k hk => ?_
  simp only at hk
  simp only [Storage.elem]
  rw [read_fill _ _ _ _ _ _ (fun d _ i h => BlockTree.get_uniform _ d i h)]
  by_cases a : k < i
  · rw [ite_eq_right (by omega), List.append_assoc, List.getElem?_append_left (by simp; omega)]
    simp [a, hk, Storage.elem]
  · by_cases b : k < i + n
    · rw [ite_eq_left (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp [List.getElem?_replicate]; omega
    · rw [ite_eq_right (by omega), List.getElem?_append_right (by simp; omega)]
      have : i + n + (k - (min i s.length + n)) = k := by omega
      simp [this, hk, Storage.elem]

theorem toList_append (s : Storage α) (vs : List α) :
    (s.append vs).toList = s.toList ++ vs.map settle := by
  refine toList_ext (by simp [append]) fun k hk => ?_
  simp only [append] at hk
  simp only [append, Storage.elem]
  rw [read_fill _ _ _ _ _ _ (fun d o i h => BlockTree.get_build _ d o i h)]
  simp only [List.getElem?_append, length_toList, getElem?_toList, getElem?_eq, Storage.elem]
  by_cases e : k < s.length
  · rw [ite_eq_right (by omega)]; simp [e]
  · rw [ite_eq_left (by omega)]
    have : s.first + k - (s.first + s.length) = k - s.length := by omega
    simp only [e, this]
    simp at hk
    simp [show k - s.length < vs.length by omega]

theorem toList_empty : (empty : Storage α).toList = [] := rfl

theorem toList_ofList (vs : List α) : (ofList vs).toList = vs.map settle := by
  simp [ofList, toList_append, toList_empty]

theorem toList_drop (s : Storage α) (n : Nat) : (s.drop n).toList = s.toList.drop n := by
  refine toList_ext (by simp [drop]) fun k hk => ?_
  simp only [drop] at hk
  simp [drop, Storage.elem, show n + k < s.length by omega, Nat.add_assoc]

theorem toList_take (s : Storage α) (n : Nat) : (s.take n).toList = s.toList.take n := by
  refine toList_ext (by simp [take]) fun k hk => ?_
  simp only [take] at hk
  simp [take, Storage.elem, show k < n by omega, show k < s.length by omega]

/-- An element is smaller than the sequence, so that a function on values
may call itself on the elements of a list. -/
theorem sizeOf_lt_of_mem [SizeOf α] (hd : sizeOf (default : α) ≤ 1) {s : Storage α} {v : α}
    (h : v ∈ s.toList) : sizeOf v < sizeOf s := by
  have : ∃ i, i < s.length ∧ s.elem i = v := by simpa [toList_eq] using h
  obtain ⟨i, _, rfl⟩ := this
  have := BlockTree.sizeOf_read_le hd s.depth s.root (s.first + i)
  cases s
  simp only [Storage.elem, Storage.mk.sizeOf_spec] at *
  omega

/-- Whether `holes` is the number of elements that lack a part. -/
def Counted (s : Storage α) : Prop := s.holes = s.toList.countP hole

theorem missingIn_eq (f : Nat → α) (n : Nat) :
    missingIn f n = ((List.range n).map f).countP hole := by
  induction n with
  | zero => rfl
  | succ n ih => simp [missingIn, ih, List.range_succ, missing, List.countP_cons]

theorem Counted.empty : (Storage.empty : Storage α).Counted := rfl

theorem Counted.push {s : Storage α} (h : s.Counted) (v : α) : (s.push v).Counted := by
  unfold Counted at *
  rw [toList_push]
  simp [Storage.push, h, missing, List.countP_cons]

theorem Counted.pushMany {s : Storage α} (h : s.Counted) (n : Nat) (v : α) :
    (s.pushMany n v).Counted := by
  unfold Counted at *
  rw [toList_pushMany]
  cases e : hole (settle v) <;> simp [Storage.pushMany, h, missing, List.countP_replicate, e]

theorem Counted.setMany {s : Storage α} (h : s.Counted) (i n : Nat) (v : α) :
    (s.setMany i n v).Counted := by
  by_cases e : i + n ≤ s.length
  · unfold Counted at *
    rw [toList_setMany _ _ _ _ e]
    have parts : s.toList.countP hole = (s.toList.take i).countP hole +
        (((s.toList.drop i).take n).countP hole + (s.toList.drop (i + n)).countP hole) := by
      rw [← List.countP_append, ← List.drop_drop, List.take_append_drop, ← List.countP_append, List.take_append_drop]
    have mid : missingIn (fun k => s.elem (i + k)) n = ((s.toList.drop i).take n).countP hole := by
      rw [missingIn_eq]
      congr 1
      apply List.ext_getElem?
      intro k
      by_cases c : k < n
      · simp [c, show i + k < s.length by omega]
      · simp [c]; omega
    have new : (List.replicate n (settle v)).countP hole = n * missing (settle v) := by
      cases c : hole (settle v) <;> simp [missing, List.countP_replicate, c]
    simp only [Storage.setMany, e, ite_true, List.countP_append, new, mid]
    split <;> omega
  · simp only [Storage.setMany, e, ite_false]; exact h

theorem Counted.append {s : Storage α} (h : s.Counted) (vs : List α) : (s.append vs).Counted := by
  unfold Counted at *
  rw [toList_append, List.countP_append, ← h]
  simp only [Storage.append, missingIn_eq]
  congr 2
  apply List.ext_getElem?
  intro i
  by_cases e : i < vs.length <;> simp [e]

theorem Counted.ofList (vs : List α) : (Storage.ofList vs).Counted := Counted.empty.append vs

theorem Counted.set {s : Storage α} (h : s.Counted) (i : Nat) (v : α) : (s.set i v).Counted := by
  unfold Counted at *
  rw [toList_set]
  by_cases e : i < s.length
  · rw [List.countP_set (by simpa using e)]
    simp [Storage.set, e, h, missing]
  · rw [List.set_eq_of_length_le (by simp; omega)]
    simp [Storage.set, e, h]

theorem Counted.drop {s : Storage α} (h : s.Counted) (n : Nat) : (s.drop n).Counted := by
  unfold Counted at *
  by_cases e : s.holes = 0
  · have z : s.toList.countP hole = 0 := by omega
    have : (s.toList.drop n).countP hole ≤ s.toList.countP hole := (List.drop_sublist _ _).countP_le
    rw [toList_drop]
    simp only [Storage.drop, e]; simp; omega
  · rw [toList_eq]
    simp only [Storage.drop, missingIn_eq]
    simp [e]
    rfl

theorem Counted.take {s : Storage α} (h : s.Counted) (n : Nat) : (s.take n).Counted := by
  unfold Counted at *
  by_cases e : s.holes = 0
  · have z : s.toList.countP hole = 0 := by omega
    have : (s.toList.take n).countP hole ≤ s.toList.countP hole := (List.take_sublist _ _).countP_le
    rw [toList_take]
    simp only [Storage.take, e]; simp; omega
  · rw [toList_eq]
    simp only [Storage.take, missingIn_eq]
    simp [e]
    rfl

end Storage

end MojoGrimoire.Interp
