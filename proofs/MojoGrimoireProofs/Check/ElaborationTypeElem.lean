import MojoGrimoireProofs.Check.ElaborationTypeBinary

/-!
The check that a place passed to a `mut` or `ref` parameter, or assigned
in place, does not go through an element of an `Int`. That check reruns the
indices with every check on. In ordinary type checking it accepts, and
keeps the state, when the place has no such element or when the rerun
fails only in a later phase.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

theorem indexed_shape (p : Program) (q : Place) (st : State) (sh : Shape)
    (h : (shapeOf p q).run st = .ok (sh,st)) : (intIndexed p q).run st = .ok (sh.2.contains .intElem,st) := by
  show tryCatch ((shapeOf p q >>= fun x => pure (x.2.contains .intElem)).run st) _ = _
  rw [StateT.run_bind,h]; rfl

theorem indexed_reads (p : Program) (q : Place) (s : State) : ∃ b, (intIndexed p q).run s = .ok (b,s) := by
  unfold intIndexed
  cases h : (shapeOf p q).run s with
  | error e =>
    refine ⟨false,?_⟩
    show tryCatch ((shapeOf p q >>= fun x => pure (x.2.contains .intElem)).run s) _ = _
    rw [StateT.run_bind,h]; rfl
  | ok pair =>
    obtain ⟨sh,out⟩ := pair
    have same : out = s := shape_readonly p q s out sh h
    subst same
    exact ⟨_,indexed_shape p q out sh h⟩

end MojoGrimoire.Check.TypeCleanup
