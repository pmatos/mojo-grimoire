import MojoGrimoire.Check.Binary

/-!
Which types `print` can write: an `Int`, a `Bool`, or a list or an array
of values it can write, nested ones included.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether `print` can write a value of type `t`: an `Int`, a `Bool`, or a
list or an array of values it can write. -/
def printable (prog : Program) : Ty → Bool
  | .int | .bool => true
  | .struct s => Ty.struct s == errorTy prog
  | .list t | .array t _ => printable prog t
  | _ => false

/-- An empty literal still without an element type in an argument of
`print` leaves its parameter pack unresolved (#1158). A literal expected
as a list or as an `Int` already has its type. A literal that supplies
arguments for a `Bool` initializer fails like a copy (`emptyMisfit`).
Calls resolve their own arguments. -/
def unresolvedPrint : Expr → Bool
  | .list (.struct "$unresolvedMethod") [.place _] => true
  | .list .unknown [] => true
  | .list t es =>
    let u := (elemOf t).toOption.getD .unknown
    es.attach.any fun ⟨e, _⟩ => match e with
      | .list .unknown xs =>
        unresolvedPrint e && emptyMisfit .call "print" u xs != .noMatchingInit .bool
      | _ => unresolvedPrint e
  | .withDrops e .. => unresolvedPrint e
  | _ => false

end MojoGrimoire.Check
