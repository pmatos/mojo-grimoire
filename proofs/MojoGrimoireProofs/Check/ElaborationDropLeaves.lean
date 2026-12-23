import MojoGrimoireProofs.Check.ElaborationDropBelow

/-!
The steps of `TypeCleanup.DropBelow` for the leaves of an expression that
the second pass never wraps: integer, Boolean and string literals, a place, a transfer and a filled
hidden cell. Each keeps its form around a wrapping of its place or value
(`Wraps`), so the wrapped check runs the same checks on the wrapped place
or value. A hidden cell that the source check fills is visible, owned and
of the value's type, so it is in the explicit state too, and filling it
there keeps the shape (`fill_cell`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- Whether an expression is a literal of one `Int`. -/
def scalarLit : Expr → Bool
  | .list .int [_] => true
  | _ => false

end MojoGrimoire.Check.TypeCleanup
