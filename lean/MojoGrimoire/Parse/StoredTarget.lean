import MojoGrimoire.Parse.Expr
import MojoGrimoire.Parse.RunsCall

/-!
The place that a `for` assigns each value to, as in `for p.x in xs`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads the place that a `for` assigns each value to, which `chain` reads, as
the assignment that starts its body (#1819). Mojo evaluates the calls in it once
more than there are rounds, which is outside the model. -/
def storedTarget (chain : P Term) : P (List Stmt) := do
  let .place p := ← chain | fail "a loop that assigns to what a call returns"
  if placeRunsCall p then fail "a loop that assigns to a place which a call finds"
  pure [.assign p (.place (.var targetName))]

end MojoGrimoire.Parse
