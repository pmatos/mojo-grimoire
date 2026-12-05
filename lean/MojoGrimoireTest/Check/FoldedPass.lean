import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Subset

/-!
The folded-condition pass on explicit bodies (#38). A program with a
constant test is checked once more with the test of an `Int` or a list
rejected. These folding programs pass that check on their explicit bodies
too, where a value dies at a condition and at a short-circuit operand.
-/

namespace MojoGrimoireTest.Check.FoldedPass

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

private def parsed (src : String) : Option Program := (parseSubset src).toOption

/-- The source passes `checkSource` and folds, and its elaboration passes
`checkElaborated`, whose folded check covers every body. -/
private def foldedRecheck (src : String) : Bool :=
  (parsed src).any fun p => (SourceProgram.ofCore? p).any fun s =>
    programFolds p && (checkSource s).toOption.any fun ir =>
      checkElaborated ir matches .ok ()

private def dyingCondition := "@fieldwise_init
struct Box(Copyable):
    var v: Int
    var xs: List[Int]

def positive(var b: Box) -> Bool:
    return b.v > 0

def main():
    var b = Box(1, [1, 2])
    if positive(b^) and True:
        print(1)
    while False:
        print(2)
"

private def dyingOperand := "def pick(var xs: List[Int], k: Int) -> Bool:
    return k > 0

def main():
    var xs: List[Int] = [1, 2]
    var k = 3
    if True or pick(xs^, k):
        print(k)
"

#guard foldedRecheck dyingCondition
#guard foldedRecheck dyingOperand

end MojoGrimoireTest.Check.FoldedPass
