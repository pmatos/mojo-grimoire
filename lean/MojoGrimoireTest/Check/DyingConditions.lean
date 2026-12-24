import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Subset

/-!
Conditions at which a value dies, on explicit bodies (#38). A borrowed struct
dies at the condition of an `if`, so the explicit condition carries its
destruction, and the explicit bodies still pass the check of elaborated
programs. Each program also has a constant test, which rules code out (#346).
-/

namespace MojoGrimoireTest.Check.DyingConditions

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

/-- The source passes `checkSource`, a condition of `main` in its elaboration
destroys a value, and the elaboration passes `checkElaborated`. -/
private def rechecked (src : String) : Bool :=
  (parseSubset src).toOption.any fun p => (SourceProgram.ofCore? p).any fun s =>
    (checkSource s).toOption.any fun ir =>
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

#guard rechecked dyingOperand
#guard rechecked dyingNegation

/-- The source passes `checkSource`. -/
private def accepted (src : String) : Bool :=
  (parseSubset src).toOption.any fun p => (SourceProgram.ofCore? p).any fun s => (checkSource s).toOption.isSome

-- A test of a list or a number stands beside a constant test in any form.
#guard accepted "def main():
    var xs: List[Int] = [1]
    while True:
        if xs:
            break
"
#guard accepted "def main():
    var n = 3
    if False:
        print(n)
    print(not n, n or 5, True or n)
"

end MojoGrimoireTest.Check.DyingConditions
