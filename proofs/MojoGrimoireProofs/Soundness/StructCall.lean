import MojoGrimoireProofs.Soundness.StructRead
import MojoGrimoireProofs.Soundness.ScalarOrder
import MojoGrimoireProofs.Soundness.ScalarBind

/-!
What a call does with the temporaries it made for its arguments once its
function returns. A construction passed to a `read` parameter of a struct
type is a temporary, in a cell of its own, which the function borrows and
leaves whole. Once the function returns, the call destroys each
temporary, the last made first: each cell then holds its blank, and no
other cell changes. The temporaries are in distinct cells, so each is
still whole when its turn comes.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The cell of the temporary that the value `x` a call made names among
the arguments `as`, when it is one. -/
def madeLoc (as : List Arg) : Made → Option Nat
  | .arg i => match as[i]? with
    | some (.temp r) => some r.loc
    | _ => none
  | .hidden _ => none

/-- Each of the values `made` that a call made is a temporary among its
arguments `as`, at the root of its cell, which holds a whole value. -/
def TempsWhole (prog : Program) (as : List Arg) (store : Array Value) (made : List Made) : Prop :=
  ∀ x ∈ made, ∃ i r, x = .arg i ∧ as[i]? = some (.temp r) ∧ r.path = [] ∧
    ∃ w t, store[r.loc]? = some w ∧ WholeValue prog t w

/-- An evaluated argument that is no operand waiting to fill a temporary:
the call makes a temporary only for an argument it passes as one. -/
def NoPendingTemp (p : Pending) : Prop := ∀ o n, p ≠ .temp o ∧ p ≠ .literal o n

end MojoGrimoire.Soundness
