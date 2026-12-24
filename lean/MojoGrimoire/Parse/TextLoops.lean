import MojoGrimoire.Parse.InferExpr

/-!
What a `for` loop over a text goes over (#1820): a list of the parts of the
text, each a view of it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The source `e` of a loop, inferred, with its type. A loop over a text goes
over its grapheme clusters, and one over what a method such as
`codepoint_slices` gives over those parts, in a list of their own (#1820). A literal
has no `bytes`. -/
def TyEnv.loopSource (prog : Program) (env : TyEnv) (e : Expr) : Expr × Option Ty :=
  let looped (p : Place) (m : Name) :=
    let t := (inferPlace prog env p).ty
    loopedPieces.any (·.1 == m) && (textTy t || viewsText t) &&
      !(m == "bytes" && t matches some (.str _))
  let e := match e with
    | .method p m [] => if looped p m then .method p ("$" ++ m) [] else e
    | e => e
  let (e, t) := inferExpr prog env .unknown e
  if textTy t || viewsText t then receiverCall t textLoop (borrowedTransfer e) [] else (e, t)

end MojoGrimoire.Parse
