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
#guard (mainBody releasedLiteral).any fun
  | .print [.call "first" [.temp "%0" (.withDrops (.list ..) [.var "p"] [] [])]] => true
  | _ => false
#guard (mainBody endsWithCall).any fun
  | .print [.withDrops (.call "len" [.call "first" [.temp "%0" (.withDrops (.list ..) [.var "p"] [] [])]])
      [] [] [.var "%0"]] => true
  | _ => false

#guard (mainBody pickRef).any fun
  | .print [.withDrops (.call "len" [.call "pick" [.list .., .temp "%0" (.transfer (.var "b"))]]) ..] => true
  | _ => false
#guard (mainBody pickMethod).any fun
  | .print [.withDrops (.call "len" [.withDrops (.method (.var "k") "pk"
      [.list .., .temp "%0" (.transfer (.var "b"))]) [] [] [.var "k"]]) ..] => true
  | _ => false

end MojoGrimoireTest.Check.HiddenCells
