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
destination even for an Int element, which has no memory origin.
An element that a saved index subscripts, as `element` tells, is bound to
a reference before the index is evaluated: its own index is checked first,
and the index may not invalidate it (#1538).
A range has no setter. Once its generic index is reached, leave
that and every following index in place. Otherwise an integer
conversion or a later index's error could come first (#239).
An index that `stays` tells is left in place: a constant, whose value is
checked before the program runs, or one that the write reads late. -/
def saveDestination (key : Name) (generic element : Place → Bool) (stays : Place → Expr → Bool) :
    Place → List Stmt × Place × Bool
  | .var x => ([], .var x, false)
  | .deref x e => ([.refDecl x e], .var x, false)
  | .field p f =>
    let (bs, q, stop) := saveDestination key generic element stays p
    (bs, .field q f, stop)
  | .transferred p =>
    let (bs, q, stop) := saveDestination key generic element stays p
    (bs, .transferred q, stop)
  | .index p i =>
    let (bs, q, stop) := saveDestination key generic element stays p
    let stop := stop || generic p
    if stop || stays p i then (bs, .index q i, stop) else
    let suffix := key ++ "_" ++ toString bs.length
    let held := "$at" ++ suffix
    let (bs, q) := if element p then (bs ++ [.refDecl held (.place q)], .var held) else (bs, q)
    let x := "$index" ++ suffix
    (bs ++ [.decl x .int (some i)], .index q (.place (.var x)), false)

end MojoGrimoire.Parse
