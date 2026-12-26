import MojoGrimoire.Check.TextPieces

/-!
Whether a list of views holds a text (#1820).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The operation on a list of views that no method of the list is: `v in views`
asks whether the list `has` a view that shows the same text. -/
inductive GatherOp where
  | has
  deriving BEq

/-- The method name of the operation. No program can write it. -/
def GatherOp.method : GatherOp → Name
  | .has => "$hasView"

/-- The operation of the method name `m` (`GatherOp.method`). -/
def GatherOp.ofMethod (m : Name) : Option GatherOp :=
  if m == GatherOp.has.method then some .has else none

/-- The parameters of the operation and its result, and whether that shows what
the first of them does. -/
def GatherOp.params : GatherOp → List Param × Ty × Bool
  | .has => ([⟨.read, "self", .list textSpan⟩, ⟨.read, "value", textSpan⟩], .bool, false)

end MojoGrimoire.Check
