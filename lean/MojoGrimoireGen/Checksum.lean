import MojoGrimoire.Core.Program

/-!
The checksum of a generated program (#502), as Csmith prints one: an `Int`
accumulator `h` that `main` declares first and every generated function
takes as `mut h: Int`, into which a program folds the values it computes,
`h = h * 31 + x`, wrapping as `Int` does. A `Bool` folds in as `1` or `0`,
by an `if`, and an integer of another type as the `Int` it converts to,
which wraps. A floating-point number or a string is printed instead: no
conversion to an `Int` holds all of its value. The checksum is printed at checkpoints, before each generated
function returns and at the end of `main`, each with the name of its
function, so that the first line that differs between two runs locates
the difference.

A `__deinit__` cannot reach `main`'s accumulator: the subset has no
global variables. A generated `__deinit__` prints its struct's name and
its fields instead, so that when and in which order values are destroyed
is part of the output, as it is part of the checksum in Csmith.

In the verbose mode every value is printed before it is folded in, so
that a shrunk program shows which value differs.
-/

namespace MojoGrimoireGen

open MojoGrimoire.Core

/-- The name of the accumulator. No other name the generators make is a
single letter. -/
def accName : Name := "h"

/-- The accumulator as a place. -/
def acc : Place := .var accName

/-- `var h: Int = 0`, which starts `main`. -/
def accDecl : Stmt := .decl accName .int (some (.int 0))

/-- `mut h: Int`, the last parameter of every generated function. -/
def accParam : Param := ⟨.mutable, accName, .int⟩

/-- `h = h * 31 + e`. -/
def foldWith (e : Expr) : Stmt :=
  .assign acc (.binary .add (.binary .mul (.place acc) (.int 31)) e)

/-- The statements that fold the value `e` of the type `t`, a number or a
`Bool`, into the accumulator, printed first in the verbose mode. A
floating-point number or a string is only printed. -/
def fold (verbose : Bool) (e : Expr) (t : Ty) : List Stmt :=
  let shown := if verbose then [Stmt.print [e]] else []
  match t with
  | .bool => shown ++ [.ifElse e [foldWith (.int 1)] [foldWith (.int 0)]]
  | .int => shown ++ [foldWith e]
  | .num (.int _) => shown ++ [foldWith (.call "Int" [e])]
  | _ => [.print [e]]

/-- The checkpoint of the function `f`: `print("f", h)`. -/
def checkpoint (f : Name) : Stmt := .print [.str f, .place acc]

/-- The conformance a generated struct copied as `c` declares, which the
printer writes and the parser reads back (#435). -/
def copyingTraits : Copying → List Name
  | .none => []
  | .explicit => ["Copyable"]
  | .implicit => ["ImplicitlyCopyable"]

end MojoGrimoireGen
