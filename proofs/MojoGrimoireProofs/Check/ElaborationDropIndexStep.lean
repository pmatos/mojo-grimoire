import MojoGrimoireProofs.Check.ArgCases
import MojoGrimoireProofs.Check.ElaborationDropIndexFit
import MojoGrimoireProofs.Check.ElaborationDropIndexLists

/-!
The step of `TypeCleanup.DropBelow` for the index of a subscript
(`checkIndex`). An index of a place that is not a list or an array is
checked as an `Int` value, and the wrapped index is too: the wrapping, or
the wrapping in the index's second wrapper, whose releases keep the shape
(`tracks_released`). An index of a list or an array goes to `checkArg`
when it is a place, a list literal or a string, and to `resultCopyLast`
otherwise. A wrapping takes the same arm, but for a list literal under its
own wrapper or under the second wrapper, which takes `resultCopyLast`:
a literal whose type is not `Int` fits neither, and a literal of `Int`s is
checked by both as the same value (`intArg_same`). The second wrapper is
never around a place or a string, which make no hidden cell
(`IndexHeld`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem same_tail (x : CheckM Unit) (tail : CheckM Unit) (ht : ∀ s, tail.run s = .ok ((),s)) :
    SameSuccess (x >>= fun _ => tail) x := by
  intro s
  cases hx : x.run s with
  | error e => rw [StateT.run_bind,hx]; rfl
  | ok pair => rw [bind_value hx,ht]

/-- An index that the check of a subscript passes as an argument: a place,
a list literal or a string. -/
def ArgForm (e : Expr) : Prop := (∃ q, e = .place q) ∨ (∃ t es, e = .list t es) ∨ (∃ v, e = .str v)

theorem argForm_wraps {i j : Expr} (w : Wraps i j) (a : ArgForm j) : ArgForm i := by
  cases w <;> first
    | exact .inl ⟨_,rfl⟩
    | exact .inr (.inl ⟨_,_,rfl⟩)
    | exact .inr (.inr ⟨_,rfl⟩)
    | (unfold withDropsOf at a; split at a <;> (rcases a with ⟨_,eq⟩ | ⟨_,_,eq⟩ | ⟨_,eq⟩ <;> cases eq))
    | (rcases a with ⟨_,eq⟩ | ⟨_,_,eq⟩ | ⟨_,eq⟩ <;> cases eq)

end MojoGrimoire.Check.TypeCleanup
