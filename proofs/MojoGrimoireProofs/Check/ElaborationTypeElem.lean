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

/-- A failing action under a handler runs the handler from the state
before the action. -/
theorem try_fails {α : Type} (x : CheckM α) (h : CheckError → CheckM α) (s : State) (e : CheckError)
    (fails : x.run s = .error e) : (tryCatch x h).run s = (h e).run s := by
  show tryCatch (x.run s) (fun e => (h e).run s) = _
  rw [fails]; rfl

end MojoGrimoire.Check.TypeCleanup
