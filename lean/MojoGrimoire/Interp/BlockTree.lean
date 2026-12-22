/-!
The tree of blocks that holds the elements of a list
(`MojoGrimoire.Interp.Storage`).

A tree of depth 0 is one block of up to 32 elements, and a tree of depth
`d + 1` has up to 32 trees of depth `d` under it, each holding the
positions that follow those of the one before. To read or replace an
element is to follow one path from the root, of at most five blocks for 33
million elements. A position that no block holds has the default value, so
each of these functions has a meaning on every tree, well formed or not,
and its theorem needs no hypothesis about the tree's shape.

A tree is never changed in place: a changed tree shares with the old one
every block off the path. An array would be faster only while nothing else
refers to it, and the interpreter often holds a value twice, once in the
store and once in the step that changes it, when each write would copy the
whole array.
-/

namespace MojoGrimoire.Interp

/-- A tree of blocks of elements. -/
inductive BlockTree (α : Type) where
  | empty
  | leaf (elems : Array α)
  | node (kids : Array (BlockTree α))

/-- The array `a` with `v` at `i`, and `pad` at the positions between its
end and `i`. -/
def setPad {β : Type} (pad : β) (a : Array β) (i : Nat) (v : β) : Array β :=
  if i < a.size then a.setIfInBounds i v
  else (a ++ Array.replicate (i - a.size) pad).push v

/-- `setPad` changes the position `i` alone, where an absent one reads as
`pad`. -/
theorem getD_setPad {β : Type} (pad : β) (a : Array β) (i j : Nat) (v : β) :
    (setPad pad a i v)[j]?.getD pad = if i = j then v else a[j]?.getD pad := by
  unfold setPad
  split
  · rw [Array.getElem?_setIfInBounds]
    split <;> simp_all
  · simp only [Array.getElem?_push, Array.size_append, Array.size_replicate, Array.getElem?_append,
      Array.getElem?_replicate]
    by_cases h : i = j
    · subst h
      rw [ite_eq_left (by omega)]; simp
    · rw [ite_eq_right (by omega), ite_eq_right h]
      split
      · rfl
      · split <;> simp_all <;> omega

namespace BlockTree

variable {α : Type}

/-- How many positions a tree of depth `d` has. -/
def width : Nat → Nat
  | 0 => 32
  | d + 1 => 32 * width d

theorem width_pos (d : Nat) : 0 < width d := by
  induction d with
  | zero => decide
  | succ d ih => simp only [width]; omega

/-- The block of a tree of depth 0. -/
def block : BlockTree α → Array α
  | .leaf a => a
  | _ => #[]

/-- The trees under a tree of a greater depth. -/
def kids : BlockTree α → Array (BlockTree α)
  | .node ks => ks
  | _ => #[]

theorem block_leaf (a : Array α) : (BlockTree.leaf a).block = a := rfl

theorem kids_node (ks : Array (BlockTree α)) : (BlockTree.node ks).kids = ks := rfl

theorem width_succ (d : Nat) : width (d + 1) = 32 * width d := rfl

variable [Inhabited α]

/-- The element at the position `i` of the tree `t` of depth `d`. -/
def get : Nat → BlockTree α → Nat → α
  | 0, t, i => t.block[i]?.getD default
  | d + 1, t, i =>
    let w := width d
    get d (t.kids[i / w]?.getD .empty) (i % w)

/-- The tree `t` of depth `d` with `v` at the position `i`. -/
def set : Nat → BlockTree α → Nat → α → BlockTree α
  | 0, t, i, v => .leaf (setPad default t.block i v)
  | d + 1, t, i, v =>
    let w := width d
    let ks := t.kids
    .node (setPad .empty ks (i / w) (set d (ks[i / w]?.getD .empty) (i % w) v))

theorem get_set (d : Nat) (t : BlockTree α) (i j : Nat) (v : α) :
    (t.set d i v).get d j = if i = j then v else t.get d j := by
  induction d generalizing t i j with
  | zero => simp only [get, set, block_leaf, getD_setPad]
  | succ d ih =>
    simp only [get, set, kids_node, getD_setPad]
    by_cases h : i / width d = j / width d
    · rw [ite_eq_left h, ih, h]
      have hi := Nat.div_add_mod i (width d)
      have hj := Nat.div_add_mod j (width d)
      by_cases e : i = j
      · simp [e]
      · rw [ite_eq_right, ite_eq_right e]
        intro m; rw [h, m] at hi; exact e (hi.symm.trans hj)
    · rw [ite_eq_right h, ite_eq_right (fun e => h (by rw [e]))]

theorem get_empty (d i : Nat) : (BlockTree.empty : BlockTree α).get d i = default := by
  induction d generalizing i with
  | zero => simp [get, block]
  | succ d ih => simp [get, kids, ih]

/-- The tree of depth `d` with `v` at every position: one block for each
level, which stands under its parent 32 times. -/
def uniform (v : α) : Nat → BlockTree α
  | 0 => .leaf (Array.replicate 32 v)
  | d + 1 => .node (Array.replicate 32 (uniform v d))

theorem get_uniform (v : α) (d i : Nat) (h : i < width d) : (uniform v d).get d i = v := by
  induction d generalizing i with
  | zero => simp only [width] at h; simp [get, uniform, block, h]
  | succ d ih =>
    have k : i / width d < 32 := by
      rw [Nat.div_lt_iff_lt_mul (width_pos d)]; exact h
    simp only [get, uniform, kids, Array.getElem?_replicate, ite_eq_left k, Option.getD_some]
    exact ih _ (Nat.mod_lt _ (width_pos d))

/-- The tree of depth `d` whose positions from `off` have the elements that
`f` gives. -/
def build (f : Nat → α) : Nat → Nat → BlockTree α
  | 0, off => .leaf (Array.ofFn fun i : Fin 32 => f (off + i))
  | d + 1, off => .node (Array.ofFn fun k : Fin 32 => build f d (off + k * width d))

theorem get_build (f : Nat → α) (d off i : Nat) (h : i < width d) :
    (build f d off).get d i = f (off + i) := by
  induction d generalizing off i with
  | zero => simp only [width] at h; simp [get, build, block, h]
  | succ d ih =>
    have k : i / width d < 32 := by
      rw [Nat.div_lt_iff_lt_mul (width_pos d)]; exact h
    simp only [get, build, kids, Array.getElem?_ofFn, dite_eq_left k, Option.getD_some]
    rw [ih _ _ (Nat.mod_lt _ (width_pos d)), Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod]

/-- The tree `t` of depth `d`, whose first position is `off`, with the
elements that `f` gives at the positions from `lo` to before `hi`. `whole`
gives a tree that lies within them. -/
def fill (whole : Nat → Nat → BlockTree α) (f : Nat → α) (lo hi : Nat) : Nat → BlockTree α → Nat → BlockTree α
  | 0, t, off =>
    let a := t.block
    .leaf (Array.ofFn fun i : Fin (max a.size (min 32 (hi - off))) =>
      if lo ≤ off + i && off + i < hi then f (off + i) else a[i.val]?.getD default)
  | d + 1, t, off =>
    let ks := t.kids
    let w := width d
    .node (Array.ofFn fun k : Fin (max ks.size (min 32 ((hi - off) / w + 1))) =>
      let o := off + k * w
      if o + w ≤ lo || hi ≤ o then ks[k.val]?.getD .empty
      else if lo ≤ o && o + w ≤ hi then whole d o
      else fill whole f lo hi d (ks[k.val]?.getD .empty) o)

theorem get_fill (whole : Nat → Nat → BlockTree α) (f : Nat → α) (lo hi : Nat)
    (hw : ∀ d o i, i < width d → (whole d o).get d i = f (o + i))
    (d : Nat) (t : BlockTree α) (off j : Nat) (h : j < width d) :
    (fill whole f lo hi d t off).get d j =
      if lo ≤ off + j ∧ off + j < hi then f (off + j) else t.get d j := by
  induction d generalizing t off j with
  | zero =>
    simp only [width] at h
    simp only [get, fill, block_leaf, Array.getElem?_ofFn]
    split
    · simp
    · rename_i n
      rw [ite_eq_right (by omega), Array.getElem?_eq_none (by omega)]
  | succ d ih =>
    have pos := width_pos d
    have k : j / width d < 32 := by
      rw [Nat.div_lt_iff_lt_mul pos]; exact h
    have dm := Nat.div_add_mod j (width d)
    have ml := Nat.mod_lt j pos
    have cm := Nat.mul_comm (width d) (j / width d)
    simp only [get, fill, kids_node, Array.getElem?_ofFn]
    split
    · simp only [Option.getD_some]
      split
      · rename_i c
        simp only [Bool.or_eq_true, decide_eq_true_eq] at c
        rw [ite_eq_right (by omega)]
      · split
        · rename_i c
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c
          rw [hw _ _ _ ml, ite_eq_left (by omega)]
          congr 1; omega
        · rw [ih _ _ _ ml]
          have e : off + j / width d * width d + j % width d = off + j := by omega
          rw [e]
    · rename_i n
      have big : (hi - off) / width d + 1 ≤ j / width d := by omega
      have : hi - off < width d * (j / width d) := by
        have := Nat.lt_mul_div_succ (hi - off) pos
        have := Nat.mul_le_mul_left (width d) big
        omega
      rw [ite_eq_right (by omega), Array.getElem?_eq_none (by omega)]

/-- The tree `t` of depth `d` with levels added above it until it has the
position `i`, and its depth. The first argument bounds the levels added. -/
def grow (i : Nat) : Nat → Nat → BlockTree α → Nat × BlockTree α
  | 0, d, t => (d, t)
  | n + 1, d, t => if i < width d then (d, t) else grow i n (d + 1) (.node #[t])

omit [Inhabited α] in
theorem width_grow (i n d : Nat) (t : BlockTree α) (h : i < width d + n) :
    i < width (grow i n d t).1 := by
  induction n generalizing d t with
  | zero => simpa [grow] using h
  | succ n ih =>
    unfold grow
    split
    · assumption
    · refine ih _ _ ?_
      have := width_pos d
      simp only [width]; omega

/-- The element at the position `i` of a tree of depth `d`, or the default
value at a position that the depth does not reach. -/
def read (d : Nat) (t : BlockTree α) (i : Nat) : α := if i < width d then t.get d i else default

theorem read_grow (i n d : Nat) (t : BlockTree α) (j : Nat) :
    (grow i n d t).2.read (grow i n d t).1 j = t.read d j := by
  induction n generalizing d t with
  | zero => rfl
  | succ n ih =>
    unfold grow
    split
    · rfl
    · rw [ih]
      have pos := width_pos d
      have ws := width_succ d
      simp only [read]
      by_cases h : j < width d
      · rw [ite_eq_left (by omega), ite_eq_left h]
        simp only [get, kids_node, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
        rfl
      · rw [ite_eq_right h]
        have : 0 < j / width d := Nat.div_pos (by omega) pos
        simp only [get, kids_node]
        rw [Array.getElem?_eq_none (by simp; omega), Option.getD_none, get_empty]
        simp

omit [Inhabited α] in
theorem sizeOf_pos [SizeOf α] (t : BlockTree α) : 1 ≤ sizeOf t := by
  cases t <;> simp <;> omega

theorem sizeOf_get_le [SizeOf α] (hd : sizeOf (default : α) ≤ 1) (d : Nat) (t : BlockTree α) (i : Nat) :
    sizeOf (t.get d i) ≤ sizeOf t := by
  induction d generalizing t i with
  | zero =>
    have := sizeOf_pos t
    simp only [get]
    cases e : t.block[i]? with
    | none => simp only [Option.getD_none]; omega
    | some v =>
      have m := Array.sizeOf_lt_of_mem (Array.mem_of_getElem? e)
      cases t <;> simp [block] at m e ⊢ <;> omega
  | succ d ih =>
    simp only [get]
    refine Nat.le_trans (ih _ _) ?_
    cases e : t.kids[i / width d]? with
    | none => have := sizeOf_pos t; simp; omega
    | some k =>
      have m := Array.sizeOf_lt_of_mem (Array.mem_of_getElem? e)
      cases t <;> simp [kids] at m e ⊢ <;> omega

theorem sizeOf_read_le [SizeOf α] (hd : sizeOf (default : α) ≤ 1) (d : Nat) (t : BlockTree α) (i : Nat) :
    sizeOf (t.read d i) ≤ sizeOf t := by
  unfold read
  split
  · exact sizeOf_get_le hd d t i
  · exact Nat.le_trans hd (sizeOf_pos t)

end BlockTree

end MojoGrimoire.Interp
