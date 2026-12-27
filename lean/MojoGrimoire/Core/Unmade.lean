import MojoGrimoire.Core.MadeCopies

/-!
The values of a variable that dies at once, as elaboration writes them.

When nothing uses the variable that a statement fills, elaboration marks its
value: a copy is not made (`unmadeOf`, #1594), and the result of a call dies as
the call ends (`unreadOf`, #1592). The interpreter runs what is left of the
statement (`Stmt.unmade?`).
-/

namespace MojoGrimoire.Core

/-- The value `e`, copied into the variable or field `y`, which dies at once:
only elaboration writes it, for a copy that is not made (#1594). -/
def unmadeOf (y : Place) (e : Expr) : Expr := .withDrops e [y] [] [y]

/-- The value that the call `e` gives the new variable `y`, which dies at
once: only elaboration writes it. The value dies as the call ends, before
the temporaries that the call borrowed (#1592). -/
def unreadOf (y : Place) (e : Expr) : Expr := .withDrops e [y] [y] []

/-- The statement that reads the value which the variable or field `y` is not given:
`_ = e` for a copy that is not made (`unmadeOf`), `_ = x` if `e` is `T(copy=x)`, and the call `e` as a
statement of its own for its unread result (`unreadOf`), without the function that a
`T(copy=x)` stands for (`Expr.uncopied`). The value of
such an `x` is a temporary, which dies after those that `x` reads. -/
def Expr.unmade? (y : Place) : Expr → Option Stmt
  | .withDrops e [x] [] [z] => if x.samePath y && z.samePath y then some (.discard e.copySource) else none
  | .withDrops e [x] [z] [] => if x.samePath y && z.samePath y then
      some (if e.copied?.isSome then .discard e.uncopied else .expr e.uncopied) else none
  | _ => none

/-- The variable or field that the statement `s` gives no value (`Expr.unmade?`),
the statement that reads the value, and what is left of `s`. -/
def Stmt.unmade? : Stmt → Option (Place × Stmt × Stmt)
  | .decl y t (some e) => (e.unmade? (.var y)).map (.var y, ·, .decl y t none)
  | .assign p e => (e.unmade? p).map (p, ·, .pass)
  | .ret (some e) => (e.unmade? (.var resultName)).map (.var resultName, ·, .ret none)
  | _ => none

end MojoGrimoire.Core
