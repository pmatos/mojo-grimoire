import MojoGrimoire.Parse.Monad

/-!
Postfixes on a call that returns a reference (#83). Each occurrence
gets a distinct key, even when two operands have the same spelling.
The key is never printed. It cannot collide with a source identifier.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Name the location for static analysis without evaluating the call. -/
def callPlace (e : Expr) : P Place := do
  let k := (← get).nextRef
  modify fun s => { s with nextRef := k + 1 }
  pure (.deref ("$ref" ++ toString k) e)

end MojoGrimoire.Parse
