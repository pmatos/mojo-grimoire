import MojoGrimoire.Check.ElaborationFold

/-! Folding observes the value inside a cleanup or a temporary fill. -/

namespace MojoGrimoireTest.Check.ElaborationFold

open MojoGrimoire.Core MojoGrimoire.Check

private def mainWith (b : List Stmt) : Program :=
  { structs := [], funs := [⟨"main", [], .noneType, b, none, false⟩] }

private def condition (e : Expr) := Stmt.ifElse e [.pass] [.pass]
private def raw := mainWith [condition (.int 1)]
private def annotated := mainWith [condition (.withDrops (.int 1) [] [] [])]
private def filled := mainWith [.decl "%0" .int none, condition (.temp "%0" (.int 1))]

#guard (SourceProgram.ofCore? raw).any fun s => (checkSource s).isOk == false
#guard programFolds raw && programFolds annotated && programFolds filled
#guard [raw, annotated, filled].all fun p =>
  match checkElaborated ⟨p⟩ with
  | .error r => r.error == .typeMismatch .bool .int
  | .ok () => false

-- A literal that does not fit in 64 bits stays a nonzero, full-precision
-- constant test to the compiler, including inside a cleanup.
private def overflow := Expr.binary .mul (.int (2 ^ 32)) (.int (2 ^ 32))
#guard (Expr.folding (.withDrops overflow [] [] [])).test == some true
#guard (Expr.folding (.temp "%0" overflow)).int == some (2 ^ 64)

end MojoGrimoireTest.Check.ElaborationFold
