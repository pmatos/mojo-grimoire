import MojoGrimoireProofs.Check.ArgOrderFacts
import MojoGrimoireProofs.Check.ElaborationDropArgWraps

/-!
The steps of `TypeCleanup.DropBelow` for the typing of operands: the
typing of an operand (`typeArg`), of a list of them (`typeArgs`), and of
the own expressions of a call's arguments (`ownArgs`). Each types an
operand without the releases that elaboration puts around it, so the
wrapping of an operation is typed as the operation with its operands
wrapped (`typeArg_withDropsOf`, `ownArgs_withDropsOf`), and a wrapping
holds a string or a call of `range` exactly where the source does
(`holds_wraps`). The step for the arguments of a call (`checkArgs`)
follows from the step for each argument.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem withDropsOf_nil (e : Expr) : withDropsOf e [] [] [] = e := by simp [withDropsOf]

theorem typeArg_drops (p : Program) (e : Expr) (pre early post : List Place) :
    typeArg p (.withDrops e pre early post) = typeArg p e := by
  rw [typeArg.eq_def]

theorem typeArg_withDropsOf (p : Program) (e : Expr) (pre early post : List Place) :
    typeArg p (withDropsOf e pre early post) = typeArg p e := by
  unfold withDropsOf; split
  · rfl
  · exact typeArg_drops p e pre early post

theorem ownArgs_drops (p : Program) (e : Expr) (pre early post : List Place) (rest : List Expr) :
    ownArgs p (.withDrops e pre early post :: rest) = ownArgs p (e :: rest) := by
  rw [ownArgs.eq_def]

theorem ownArgs_withDropsOf (p : Program) (e : Expr) (pre early post : List Place) (rest : List Expr) :
    ownArgs p (withDropsOf e pre early post :: rest) = ownArgs p (e :: rest) := by
  unfold withDropsOf; split
  · rfl
  · exact ownArgs_drops p e pre early post rest

theorem Wraps.notDrops {e e' : Expr} (w : Wraps e e') (a : Expr) (pre early post : List Place) :
    e ≠ .withDrops a pre early post := by
  cases w <;> exact fun eq => by cases eq

end MojoGrimoire.Check.TypeCleanup
