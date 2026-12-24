import MojoGrimoire.Core.Syntax

/-!
The values of a variable that dies at once, as elaboration writes them.

When nothing uses the variable that a statement fills, elaboration marks its
value: a copy is not made (`unmadeOf`, #1594), and the result of a call dies as
the call ends (`unreadOf`, #1592). The interpreter runs what is left of the
statement (`Stmt.unmade?`).
-/

namespace MojoGrimoire.Core

/-- The value `e`, copied into the variable `y`, which dies at once: only
elaboration writes it, for a copy that is not made (#1594). -/
def unmadeOf (y : Name) (e : Expr) : Expr := .withDrops e [.var y] [] [.var y]

/-- The value that the call `e` gives the new variable `y`, which dies at
once: only elaboration writes it. The value dies as the call ends, before
the temporaries that the call borrowed (#1592). -/
def unreadOf (y : Name) (e : Expr) : Expr := .withDrops e [.var y] [.var y] []

/-- The statement that reads the value which the variable `y` is not given:
`_ = e` for a copy that is not made (`unmadeOf`), and the call `e` as a
statement of its own for its unread result (`unreadOf`). -/
def Expr.unmade? (y : Name) : Expr → Option Stmt
  | .withDrops e [.var x] [] [.var z] => if x == y && z == y then some (.discard e) else none
  | .withDrops e [.var x] [.var z] [] => if x == y && z == y then some (.expr e) else none
  | _ => none

/-- The variable that the statement `s` gives no value (`Expr.unmade?`),
the statement that reads the value, and what is left of `s`. -/
def Stmt.unmade? : Stmt → Option (Name × Stmt × Stmt)
  | .decl y t (some e) => (e.unmade? y).map (y, ·, .decl y t none)
  | .assign (.var y) e => (e.unmade? y).map (y, ·, .pass)
  | .ret (some e) => (e.unmade? resultName).map (resultName, ·, .ret none)
  | _ => none

end MojoGrimoire.Core
