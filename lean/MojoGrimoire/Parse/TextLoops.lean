import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Parse.TextIters

/-!
What a `for` loop over a text goes over (#1820): a list of the parts of the
text, each a view of it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The source `e` of a loop, inferred, with its type. A loop over a text goes
over its grapheme clusters, and one over an iterator over a text over the
parts that it gives, in a list of their own (#1820). -/
def TyEnv.loopSource (prog : Program) (env : TyEnv) (e : Expr) : Expr × Option Ty :=
  let (e, t) := iterPieces false (inferExpr prog env .unknown e)
  if textTy t || viewsText t then receiverCall t textLoop (borrowedTransfer e) [] else (e, t)

end MojoGrimoire.Parse
