import MojoGrimoire.Check.Methods

/-!
`not` on a struct's `__bool__` test that elaboration has wrapped in
releases (#38). The test takes only a `Bool`, wrapped or not
(`boolTestOf`): before, a wrapped test of an `Int` passed as `not` of an
`Int`, so the check of the elaborated form accepted what the check of the
source rejects, and its failure did not follow the source's.
-/

namespace MojoGrimoireTest.Check.BoolTestDrops

open MojoGrimoire.Core MojoGrimoire.Check

private def test : Expr := .call (methodCallee "S" "__bool__") [.place (.var "s")]

private def wrapped : Expr := .withDrops test [] [] [.var "s"]

private def rejects : Except CheckError Ty → Bool
  | .error (.typeMismatch .bool .int) => true
  | _ => false

private def accepts : Except CheckError Ty → Bool
  | .ok .bool => true
  | _ => false

#guard rejects (methodUnaryTy {structs := [], funs := []} .not test .int)
#guard rejects (methodUnaryTy {structs := [], funs := []} .not wrapped .int)
#guard accepts (unaryTy .not .int)
#guard accepts (methodUnaryTy {structs := [], funs := []} .not wrapped .bool)

end MojoGrimoireTest.Check.BoolTestDrops
