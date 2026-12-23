import MojoGrimoireProofs.Check.ElaborationFold

/-! Folding observes the value inside a cleanup or a temporary fill. -/

namespace MojoGrimoireTest.Check.ElaborationFold

open MojoGrimoire.Core MojoGrimoire.Check

private def condition (e : Expr) := Stmt.ifElse e [.pass] [.pass]

-- A literal that does not fit in 64 bits stays a nonzero, full-precision
-- constant test to the compiler, including inside a cleanup.
private def overflow := Expr.binary .mul (.int (2 ^ 32)) (.int (2 ^ 32))
#guard (Expr.folding (.withDrops overflow [] [] [])).test == some true
#guard (Expr.folding (.temp "%0" overflow)).int == some (2 ^ 64)

end MojoGrimoireTest.Check.ElaborationFold
