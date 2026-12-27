import MojoGrimoireProofs.Check.EndJoin

/-!
The end check after the join of an `if` and after a loop. The record
after the join of two branches widens the record of each branch, so when
it may end, so may the record of each branch that has the invariant
`PartsLinked` (`mayEnd_join_left`, `mayEnd_join_right`), when neither branch
moved out a part at depth `start` or above (`uncut`), as an initializer never
moves its receiver. A loop joins
its records keeping the uninitialized parts of the left one; the record it
joins widens the right one when those parts cover the right one's, which
is what the check of a loop asks of the body's first pass
(`mayEnd_loop_left`, `mayEnd_loop_right`). Here `start` is the depth from
which parts count: 1 for the `self` of `__deinit__`, 0 otherwise, as the
end of a variable takes it.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The record after the join of two branches widens the left one. -/
theorem Widens.join_left (v w : VarState) :
    Widens v { joinMay v w with uninit := joinUninit v.uninit w.uninit } where
  uninit _ mem := joinUninit_covers_left mem
  moved _ mem := mem_union.mpr (Or.inl mem)
  held _ mem := joinUninit_covers_left mem
  touched _ mem := mem_union.mpr (Or.inl mem)
  pieces _ mem := mem_union.mpr (Or.inl mem)

/-- The record after the join of two branches widens the right one. -/
theorem Widens.join_right (v w : VarState) :
    Widens w { joinMay v w with uninit := joinUninit v.uninit w.uninit } where
  uninit _ mem := joinUninit_covers_right mem
  moved _ mem := mem_union.mpr (Or.inr mem)
  held _ mem := joinUninit_covers_right mem
  touched _ mem := mem_union.mpr (Or.inr mem)
  pieces _ mem := mem_union.mpr (Or.inr mem)

/-- The record that a loop joins widens its left one. -/
theorem Widens.joinMay_left (v w : VarState) : Widens v (joinMay v w) where
  uninit u mem := ⟨u, mem, List.prefix_refl _⟩
  moved _ mem := mem_union.mpr (Or.inl mem)
  held _ mem := joinUninit_covers_left mem
  touched _ mem := mem_union.mpr (Or.inl mem)
  pieces _ mem := mem_union.mpr (Or.inl mem)

/-- The record that a loop joins widens its right one when the left one's
uninitialized parts cover the right one's. -/
theorem Widens.joinMay_right {v w : VarState} (cover : ∀ u ∈ w.uninit, ∃ u' ∈ v.uninit, u' <+: u) :
    Widens w (joinMay v w) where
  uninit := cover
  moved _ mem := mem_union.mpr (Or.inr mem)
  held _ mem := joinUninit_covers_right mem
  touched _ mem := mem_union.mpr (Or.inr mem)
  pieces _ mem := mem_union.mpr (Or.inr mem)

/-- A record that the record of `w` widens may end only if `w`'s may: the
contrapositive of `cannotEnd_widens`. -/
theorem mayEnd_of_widens {prog : Program} {start : Nat} {v w : VarState}
    (linked : PartsLinked prog start v) (widens : Widens v w) (uncut : ∀ m ∈ w.moved, start < m.length)
    (fine : cannotEnd prog v.ty w.uninit w.moved w.held w.touched w.pieces start = false) :
    cannotEnd prog v.ty v.uninit v.moved v.held v.touched v.pieces start = false := by
  cases bad : cannotEnd prog v.ty v.uninit v.moved v.held v.touched v.pieces start
  · rfl
  · rw [cannotEnd_widens linked widens uncut bad] at fine
    cases fine

/-- When the record after the join of two branches may end, so may the
left branch's record. -/
theorem mayEnd_join_left {prog : Program} {start : Nat} {v w : VarState}
    (linked : PartsLinked prog start v) (uncut : ∀ m ∈ union v.moved w.moved, start < m.length)
    (fine : cannotEnd prog v.ty (joinUninit v.uninit w.uninit) (union v.moved w.moved)
      (joinUninit v.held w.held) (union v.touched w.touched) (union v.pieces w.pieces) start = false) :
    cannotEnd prog v.ty v.uninit v.moved v.held v.touched v.pieces start = false :=
  mayEnd_of_widens linked (Widens.join_left v w) uncut fine

/-- When the record after the join of two branches may end, so may the
right branch's record, a record of the same variable. -/
theorem mayEnd_join_right {prog : Program} {start : Nat} {v w : VarState}
    (linked : PartsLinked prog start w) (ty : w.ty = v.ty) (uncut : ∀ m ∈ union v.moved w.moved, start < m.length)
    (fine : cannotEnd prog v.ty (joinUninit v.uninit w.uninit) (union v.moved w.moved)
      (joinUninit v.held w.held) (union v.touched w.touched) (union v.pieces w.pieces) start = false) :
    cannotEnd prog w.ty w.uninit w.moved w.held w.touched w.pieces start = false := by
  rw [← ty] at fine
  exact mayEnd_of_widens linked (Widens.join_right v w) uncut fine

/-- When the record that a loop joins may end, so may its left record. -/
theorem mayEnd_loop_left {prog : Program} {start : Nat} {v w : VarState}
    (linked : PartsLinked prog start v) (uncut : ∀ m ∈ union v.moved w.moved, start < m.length)
    (fine : cannotEnd prog v.ty v.uninit (union v.moved w.moved)
      (joinUninit v.held w.held) (union v.touched w.touched) (union v.pieces w.pieces) start = false) :
    cannotEnd prog v.ty v.uninit v.moved v.held v.touched v.pieces start = false :=
  mayEnd_of_widens linked (Widens.joinMay_left v w) uncut fine

/-- When the record that a loop joins may end, so may its right record, a
record of the same variable whose uninitialized parts the left one's
cover. -/
theorem mayEnd_loop_right {prog : Program} {start : Nat} {v w : VarState}
    (linked : PartsLinked prog start w) (ty : w.ty = v.ty) (uncut : ∀ m ∈ union v.moved w.moved, start < m.length)
    (cover : ∀ u ∈ w.uninit, ∃ u' ∈ v.uninit, u' <+: u)
    (fine : cannotEnd prog v.ty v.uninit (union v.moved w.moved)
      (joinUninit v.held w.held) (union v.touched w.touched) (union v.pieces w.pieces) start = false) :
    cannotEnd prog w.ty w.uninit w.moved w.held w.touched w.pieces start = false := by
  rw [← ty] at fine
  exact mayEnd_of_widens linked (Widens.joinMay_right cover) uncut fine

/-- Two branches that both reach their ends, neither in a handler that no
error reaches, join variable by variable, so
the results above apply to each variable of an `if`; the drops proof of
#34 step 5 and #35 step 3 read the joined records through it. -/
theorem joinStates_vars {a b : State} (left : a.live = true) (right : b.live = true)
    (reached : a.phantom = false) (reached' : b.phantom = false) :
    (joinStates a b).vars = List.zipWith
      (fun v w => { joinMay v w with uninit := joinUninit v.uninit w.uninit }) a.vars b.vars := by
  unfold joinStates
  simp [left, right, reached, reached']

end MojoGrimoire.Check
