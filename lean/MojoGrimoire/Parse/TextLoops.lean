import MojoGrimoire.Parse.IteratorLoops
import MojoGrimoire.Parse.TextIters

/-!
What a `for` loop over a text goes over (#1820): a list of the parts of the
text, each a view of it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the iterator `e` puts parts of a text into tuples: it is a call of
`enumerate`, `zip` or `product` over a list of them. -/
def pairsParts : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, .call f args => args.any fun
    | .callValue (.list u) (.call g _) [] =>
      u == textSpan && (stringOp g).any (· matches .pieces (.units ..) _) &&
        (["enumerate", "zip", "product"].map iteratorCallee).contains f
    | .callValue _ a [] => pairsParts fuel a
    | _ => false
  | _, _ => false

/-- The source `e` of a loop, inferred, with its type. A loop over a text goes
over its grapheme clusters, and one over an iterator over a text over the
parts that it gives, in a list of their own (#1820). A tuple of such parts is one
that the iterator itself makes, whose type says what they show. -/
def TyEnv.loopSource (prog : Program) (env : TyEnv) (e : Expr) : Expr × Option Ty :=
  let r := env.walkedSource prog e
  let r := if pairsParts 64 r.1 then inferExpr prog env .unknown e else r
  let (e, t) := iterPieces false r
  if textTy t || viewsText t then receiverCall t textLoop (borrowedTransfer e) [] else (e, t)

end MojoGrimoire.Parse
