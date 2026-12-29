import MojoGrimoireProofs.Soundness.CheckerReads

/-!
What the checks of literals, their elements and indices read. They put
their errors in an order of their own and mark some of them
(`MojoGrimoire.Check.ElemOrder`, #335), which changes no check that succeeds:
each reads the state when the check it wraps does.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace CheckReads

/-- Putting the errors of an index in order does not change what a check reads. -/
theorem indexOrder {α : Type} {x : CheckM α} {s} {P} (prog : Program) (base : Option Ty) (i : Expr)
    (typing : CheckM Unit) (h : CheckReads x s P) : CheckReads (Check.indexOrder prog base i typing x) s P := by
  refine catchAll h fun err => ?_
  dsimp only
  repeat' first | exact fail _ | split | (apply afterAny; intro _ _)

/-- Nor does putting those of a literal of a written type in order, or taking their marks off. -/
theorem typedOrder {α : Type} {x : CheckM α} {s} {P} (typing : CheckM Unit) (h : CheckReads x s P) :
    CheckReads (Check.typedOrder typing x) s P := by
  refine catchAll h fun err => ?_
  dsimp only
  repeat' first | exact fail _ | split | (apply afterAny; intro _ _)

theorem plainly {α : Type} {x : CheckM α} {s} {P} (h : CheckReads x s P) : CheckReads (Check.plainly x) s P :=
  catchAll h fun _ => fail _

/-- What a check reads does not change when it succeeds as another does. -/
theorem sameOk {α : Type} {x y : CheckM α} {s} {P} (h : CheckReads y s P) (same : Check.SameOk x y) :
    CheckReads x s P :=
  fun c a s' ok => h c a s' ((same _ _).mp ok)

/-- Nor does it when the errors of an argument's indices are marked. -/
theorem elementOwn {α β : Type} {x : CheckM α} {f : α → CheckM β} {s} {P} (callee : Name) (load : ArgLoad)
    (rest : Option (CheckError → CheckM Unit)) (h : CheckReads (x >>= f) s P) :
    CheckReads (Check.elementOwn callee load rest x >>= f) s P :=
  h.sameOk ((Check.elementOwn_agrees callee load rest x).bind fun _ => .refl _)

end CheckReads

end MojoGrimoire.Soundness
