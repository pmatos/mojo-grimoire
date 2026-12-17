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

/-- Bind the element in which the place `p` lies, as `element` tells, to the
reference `held`, and name it in `q`, what is left of `p`: `p` itself, or the
base of an element of an `Int`, which has no memory origin of its own. An
element that is bound already stays. -/
def bindElement (element : Place → Bool) (held : Name) : Place → Place → List Stmt × Place
  | _, .var x => ([], .var x)
  | .index p i, .index q j =>
    if element (.index p i) then ([.refDecl held (.place (.index q j))], .var held) else
    let (bs, q) := bindElement element held p q
    (bs, .index q j)
  | p, q => if element p then ([.refDecl held (.place q)], .var held) else ([], q)

mutual
/-- Save each call root and each computed index once, in source order.
The read and write of an augmented assignment then share the same
destination even for an Int element, which has no memory origin.
An element that a saved index subscripts is bound to a reference before the
index is evaluated (`bindElement`): its own index is checked first,
and the index may not invalidate it (#1538).
A range has no setter. Once its generic index is reached, leave
that and every following index in place. Otherwise an integer
conversion or a later index's error could come first (#239).
An index that `stays` tells is left in place: a constant, whose value is
checked before the program runs, or one that the write reads late. Of an
index that the write reads `late` and that runs a call, the call and the
indices in it are saved, the reference that the call returns as a reference,
and the place itself is left. -/
def saveDestination (key : Name) (generic element : Place → Bool) (stays late : Place → Expr → Bool) :
    Place → List Stmt × Place × Bool
  | .var x => ([], .var x, false)
  | .deref x e => ([.refDecl x e], .var x, false)
  | .field p f =>
    let (bs, q, stop) := saveDestination key generic element stays late p
    (bs, .field q f, stop)
  | .transferred p =>
    let (bs, q, stop) := saveDestination key generic element stays late p
    (bs, .transferred q, stop)
  | .index p i =>
    let (bs, q, stop) := saveDestination key generic element stays late p
    let stop := stop || generic p
    if stop || stays p i then (bs, .index q i, stop) else
    let suffix := key ++ "_" ++ toString bs.length
    let (bound, q) := bindElement element ("$at" ++ suffix) p q
    let bs := bs ++ bound
    let x := "$index" ++ suffix
    if late p i then
      let (inner, i) := saveLate suffix generic element stays late i
      (bs ++ inner, .index q i, false)
    else (bs ++ [.decl x .int (some i)], .index q (.place (.var x)), false)

/-- What of the index `i`, which a write reads late, is saved before the
value, and what is left of `i`. An index may be written as a literal of one
element, at any depth. -/
def saveLate (key : Name) (generic element : Place → Bool) (stays late : Place → Expr → Bool) :
    Expr → List Stmt × Expr
  | .place r =>
    let (inner, r, _) := saveDestination key generic element stays late r
    (inner, .place r)
  | .list .unknown [e] => saveLate key generic element stays late e
  | e => ([.refDecl ("$index" ++ key) e], .place (.var ("$index" ++ key)))
end

end MojoGrimoire.Parse
