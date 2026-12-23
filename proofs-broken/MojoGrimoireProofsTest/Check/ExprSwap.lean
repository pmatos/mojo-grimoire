import MojoGrimoireProofs.Check.ElaborationSwapExpr
import MojoGrimoire.Parse.Subset

/-!
Whole programs with releases around expressions, which the source check
accepts and the recheck of the explicit program accepts too (#38). Each
source puts a release around one form: a list literal, a call, a binary
operation, a short-circuit with a release around its right operand and
another around the whole operation, and a literal with a release passed
to `len`, which `len` then types as any other list operand.
-/

namespace MojoGrimoireTest.Check.ExprSwap

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse

#guard anyStmt literal fun | .decl "l" _ (some (.withDrops (.list ..) [.var "p"] [] [])) => true | _ => false
#guard anyStmt lenOfLiteral fun
  | .print [.call "len" [.withDrops (.list ..) [.var "p"] [] []]] => true
  | _ => false

end MojoGrimoireTest.Check.ExprSwap
