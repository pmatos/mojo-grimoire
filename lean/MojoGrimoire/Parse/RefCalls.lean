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

/-- Save each call root and each computed index once, in source order.
The read and write of an augmented assignment then share the same
destination even for an Int element, which has no memory origin. -/
def saveDestination (key : Name) : Place → List Stmt × Place
  | .var x => ([], .var x)
  | .deref x e => ([.refDecl x e], .var x)
  | .field p f =>
    let (bs, q) := saveDestination key p
    (bs, .field q f)
  | .transferred p =>
    let (bs, q) := saveDestination key p
    (bs, .transferred q)
  | .index p i =>
    let (bs, q) := saveDestination key p
    if i matches .int _ then (bs, .index q i) else
    let x := "$index" ++ key ++ "_" ++ toString bs.length
    (bs ++ [.decl x .int (some i)], .index q (.place (.var x)))

end MojoGrimoire.Parse
