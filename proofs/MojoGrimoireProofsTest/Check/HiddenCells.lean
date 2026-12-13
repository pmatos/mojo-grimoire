import MojoGrimoireProofs.Check.ElaborationHidden
import MojoGrimoireProofs.Check.ElaborationWrapsSource
import MojoGrimoire.Parse.Subset

/-!
Whole programs whose explicit form fills a hidden cell, declared before
the statement and destroyed after it, with a release inside the value it
holds or around the call that borrows it (#38). The source check accepts
each and the recheck of the explicit program accepts it too. The guards
also pin the explicit form, so that each keeps exercising a filled cell
(`Expr.temp`) next to a release (`Expr.withDrops`). The last three
move a place into a hidden cell after a literal that reads it.
-/

namespace MojoGrimoireTest.Check.HiddenCells

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse

/-- The source passes `checkSource` and its elaboration passes
`checkElaborated`. -/
private def rechecks (src : String) : Bool :=
  match parseSubset src with
  | .error _ => false
  | .ok p => match SourceProgram.ofCore? p with
    | none => false
    | some s => (checkSource s).toOption.any fun ir => (checkElaborated ir).isOk

/-- The body of `main` in the elaborated program. -/
private def mainBody (src : String) : List Stmt :=
  match parseSubset src with
  | .error _ => []
  | .ok p => ((elabProgram p).funs.find? (·.name == "main")).elim [] (·.body)

private def header : String :=
  "@fieldwise_init\nstruct P(Copyable):\n    var x: Int\n\n" ++
  "def first(ref l: List[Int]) -> ref[l] List[Int]:\n    return l\n\n" ++
  "def firstInt(ref a: Int) -> ref[a] Int:\n    return a\n\n"

/-- A literal origin, with no release. -/
private def literal : String :=
  header ++ "def main():\n    print(first([1, 2, 3]))\n"

/-- A literal origin that holds the last use of `p`. -/
private def releasedLiteral : String :=
  header ++ "def main():\n    var p = P(1)\n    print(first([p.x, 2]))\n"

/-- A sum origin that holds the last use of `p`. -/
private def releasedSum : String :=
  header ++ "def main():\n    var p = P(1)\n    print(firstInt(p.x + 1))\n"

/-- A cell that dies with the call of `len` that reads the reference. -/
private def endsWithCall : String :=
  header ++ "def main():\n    var p = P(1)\n    print(len(first([p.x, 2])))\n"

#guard match mainBody literal with
  | [.decl "%0" (.list .int) none, .print [.call "first" [.temp "%0" (.list _ [.int 1, .int 2, .int 3])]],
      .drop (.var "%0")] => true
  | _ => false
#guard rechecks literal
#guard (mainBody releasedLiteral).any fun
  | .print [.call "first" [.temp "%0" (.withDrops (.list ..) [.var "p"] [] [])]] => true
  | _ => false
#guard rechecks releasedLiteral
#guard (mainBody releasedSum).any fun
  | .print [.call "firstInt" [.temp "%0" (.withDrops (.binary .add ..) [.var "p"] [] [])]] => true
  | _ => false
#guard rechecks releasedSum
#guard (mainBody endsWithCall).any fun
  | .print [.withDrops (.call "len" [.call "first" [.temp "%0" (.withDrops (.list ..) [.var "p"] [] [])]])
      [] [] [.var "%0"]] => true
  | _ => false
#guard rechecks endsWithCall

/-- A literal argument that reads `b`, before an origin argument that
moves `b` into a hidden cell: the literal is built before `b` is given
up, as with a plain `b^`. The pinned compiler accepts all three and
prints `2`. -/
private def pickRef : String :=
  "def pick(a: List[Int], ref b: List[Int]) -> ref[b] List[Int]:\n    return b\n\n" ++
  "def main():\n    var b: List[Int] = [1, 2]\n    print(len(pick([b[0]], b^)))\n"

private def pickRead : String :=
  "def pick(a: List[Int], b: List[Int]) -> ref[b] List[Int]:\n    return b\n\n" ++
  "def main():\n    var b: List[Int] = [1, 2]\n    print(len(pick([b[0]], b^)))\n"

private def pickMethod : String :=
  "@fieldwise_init\nstruct K(Copyable):\n    var n: Int\n\n" ++
  "    def pk(self, a: List[Int], ref b: List[Int]) -> ref[b] List[Int]:\n        return b\n\n" ++
  "def main():\n    var k = K(1)\n    var b: List[Int] = [1, 2]\n    print(len(k.pk([b[0]], b^)))\n"

#guard (mainBody pickRef).any fun
  | .print [.withDrops (.call "len" [.call "pick" [.list .., .temp "%0" (.transfer (.var "b"))]]) ..] => true
  | _ => false
#guard rechecks pickRef
#guard rechecks pickRead
#guard (mainBody pickMethod).any fun
  | .print [.withDrops (.call "len" [.withDrops (.method (.var "k") "pk"
      [.list .., .temp "%0" (.transfer (.var "b"))]) [] [] [.var "k"]]) ..] => true
  | _ => false
#guard rechecks pickMethod

end MojoGrimoireTest.Check.HiddenCells
