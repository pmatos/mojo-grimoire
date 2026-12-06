import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Subset

/-!
The folded-condition pass on explicit bodies (#38). A program with a
constant test is checked once more with the test of an `Int` or a list
rejected. In these folding programs a borrowed struct dies at a condition,
so the explicit condition carries its destruction, and the explicit bodies
still pass that check.
-/

namespace MojoGrimoireTest.Check.FoldedPass

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse

mutual
/-- Whether `e` holds a `withDrops` that destroys something. -/
private def hasWrap : Expr → Bool
  | .withDrops _ pre early post => !(pre ++ early ++ post).isEmpty
  | .call _ es | .list _ es | .listInit _ es | .method _ _ es => anyWrap es
  | .unary _ a | .temp _ a => hasWrap a
  | .binary _ a b => hasWrap a || hasWrap b
  | _ => false

/-- Whether one of `es` does (`hasWrap`). -/
private def anyWrap : List Expr → Bool
  | [] => false
  | e :: es => hasWrap e || anyWrap es
end

/-- The source passes `checkSource` and folds, a condition of `main` in its
elaboration destroys a value, and the elaboration passes `checkElaborated`,
whose folded check covers every body. -/
private def foldedRecheck (src : String) : Bool :=
  (parseSubset src).toOption.any fun p => (SourceProgram.ofCore? p).any fun s =>
    programFolds p && (checkSource s).toOption.any fun ir =>
      ((ir.core.funs.find? (·.name == "main")).any fun fd => fd.body.any fun
        | .ifElse c _ _ => hasWrap c
        | _ => false) &&
      checkElaborated ir matches .ok ()

private def box := "@fieldwise_init
struct Box(Copyable):
    var v: Int
    var xs: List[Int]

def positive(b: Box) -> Bool:
    return b.v > 0

"

private def dyingOperand := box ++ "def main():
    var b = Box(1, [1, 2])
    var flag = True
    if flag and positive(b):
        print(1)
    while False:
        print(2)
"

private def dyingNegation := box ++ "def main():
    var b = Box(1, [1, 2])
    if not positive(b):
        print(1)
    while False:
        print(2)
"

#guard foldedRecheck dyingOperand
#guard foldedRecheck dyingNegation

end MojoGrimoireTest.Check.FoldedPass
