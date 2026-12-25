import MojoGrimoire.Elab.Late

/-!
When the variables of a pattern die (#1825).

`for i, var x in pairs` holds each pair in a hidden variable, to which `i` refers,
and copies its second element into `x`. When both die at once, the pair dies first
and `x` after it, as if `x` were declared before the pair. A pattern whose names all
own their values moves them out, which leaves nothing of the pair.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The slots `owned`, in the order in which they die, after a declaration of `x` with
the value `value`: those of `x` stand right after the hidden tuple of which this is a
part, if there is one (`isUnpacked`). -/
def takenAfter (sl : Slots) (x : Name) (value : Option Expr) (owned : List Place) : List Place :=
  match value with
  | some (.place p) =>
    if !isUnpacked (splitPlace p).1 then owned else
    let own := fun q : Place => (splitPlace q).1 == x
    let whole := fun q : Place => (sl.of p).contains q && isUnpacked (splitPlace q).1
    let (ahead, rest) := (owned.filter (!own ·)).span (!whole ·)
    if rest.isEmpty then owned else ahead ++ rest.take 1 ++ owned.filter own ++ rest.drop 1
  | _ => owned

end MojoGrimoire.Elab
