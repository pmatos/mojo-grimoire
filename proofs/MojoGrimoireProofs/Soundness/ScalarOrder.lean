import MojoGrimoireProofs.Soundness.Runs
import MojoGrimoireProofs.Soundness.LoadFirst
import MojoGrimoireProofs.Soundness.ScalarArgs

/-!
The order in which operands and arguments are evaluated and read, stated
over the machines that the runs of an operation's parts leave: the store
and the lines printed. A variable operand is located, not read
(`operandVar`); an operand that is no place and is not a subscript read
late is evaluated at once, the calls in it with their effects
(`operandNow`), which, when no call in it runs code of a struct, is
every operand that is no place.
An arithmetic or comparison operator evaluates its left operand, then its
right one from the machine the left one leaves, and reads both from the
machine the right one leaves. `and` and `or` read their left operand
once it is evaluated, before the right one runs, which runs only when
the left one does not decide. A call evaluates its arguments left to
right, each from the machine the one before it leaves, reads them from
the machine the last one leaves, and runs the function from there.
`print` evaluates its arguments left to right, each from the machine the
one before it leaves, reads them all from the machine the last one
leaves, and writes its line there, after every line its arguments wrote.
The reads change nothing, so the order among them does not show.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An operand that a read gives, with no change, as `operandValue`
says: a scalar value, or a part of a cell, a field or an element, that
holds a scalar. -/
def Loads (store : Array Value) (o : Operand) : Prop :=
  ∃ t, OperandAt store t o ∧ (t = .int ∨ t = .bool)

/-- An evaluated argument that a read gives, with no change, as
`pendingValue` says: a copy or a load of an operand that loads, a value,
or a cell passed by reference. -/
def PendingLoads (store : Array Value) : Pending → Prop
  | .copy o | .load o => Loads store o
  | .arg _ => True
  | _ => False

/-- One argument of `print`, evaluated by `operand`: a string literal is
kept as it is, and any other expression is evaluated into an operand,
not read. -/
def printPart (operand : Expr → EvalM Operand) : Expr → EvalM (Sum String Operand)
  | .str t => pure (.inl t)
  | a => do pure (.inr (← operand a))

/-- An argument of `print` that is no string literal is evaluated into an
operand. -/
theorem printPart_operand (operand : Expr → EvalM Operand) {a : Expr} (notStr : ∀ t, a ≠ .str t) :
    printPart operand a = (do pure (.inr (← operand a))) := by
  cases a <;> first | exact absurd rfl (notStr _) | rfl

/-- An evaluated argument of `print` that a read gives, with no change: a
string literal, or an operand of some type. -/
def PartLoads (store : Array Value) : Sum String Operand → Prop
  | .inl _ => True
  | .inr o => ∃ t, OperandAt store t o

/-- The text that `print` writes of an evaluated argument, read from
`store`. -/
def partText (store : Array Value) : Sum String Operand → String
  | .inl t => t
  | .inr o => (operandValue store o).narrow.show

/-- Once every argument of `print` is evaluated, the evaluated arguments
are given in order, and nothing changes. -/
theorem partsDone {operand : Expr → EvalM Operand} {m : Machine}
    {post : List (Sum String Operand) → Machine → Prop} (h : post [] m) :
    RunsAs (([] : List Expr).mapM (printPart operand)) m post :=
  RunsAs.pure h

end MojoGrimoire.Soundness
