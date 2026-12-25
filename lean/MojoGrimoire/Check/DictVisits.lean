import MojoGrimoire.Check.Change
import MojoGrimoire.Check.Ref
import MojoGrimoire.Core.Dict

/-!
The start of a loop over a dictionary or a deque (#1822). Its iterator is a pointer to the whole collection, and a
call that is given a pointer that may change a place ends the references into it.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Records what the hidden reference `x` to `e`, the pairs of a dictionary or the elements of a deque that a loop
visits, changes when the program may change the collection here: the references to its elements and values end. -/
def startVisit (prog : Program) (x : Name) (e : Expr) : CheckM Unit := do
  unless x.startsWith visitedName do return
  match e with
  | .place (.field p _) | .method (.field p _) _ _ => if ← mayChange p then changePlace prog p
  | _ => pure ()

end MojoGrimoire.Check
