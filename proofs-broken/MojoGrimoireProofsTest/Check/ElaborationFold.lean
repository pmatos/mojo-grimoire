import MojoGrimoireProofs.Check.ElaborationFold

/-! Folding observes the value inside a cleanup or a temporary fill. -/

namespace MojoGrimoireTest.Check.ElaborationFold

open MojoGrimoire.Core MojoGrimoire.Check

private def mainWith (b : List Stmt) : Program :=
  { structs := [], funs := [⟨"main", [], .noneType, b, none⟩] }
private def raw := mainWith [condition (.int 1)]
private def annotated := mainWith [condition (.withDrops (.int 1) [] [] [])]
private def filled := mainWith [.decl "%0" .int none, condition (.temp "%0" (.int 1))]

#guard (SourceProgram.ofCore? raw).any fun s => (checkSource s).isOk == false
#guard programFolds raw && programFolds annotated && programFolds filled
#guard [raw, annotated, filled].all fun p =>
  match checkElaborated ⟨p⟩ with
  | .error r => r.error == .typeMismatch .bool .int
  | .ok () => false

end MojoGrimoireTest.Check.ElaborationFold
