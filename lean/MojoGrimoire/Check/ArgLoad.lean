import MojoGrimoire.Check.ArgOrder
import MojoGrimoire.Check.Pass

/-!
How a call obtains each of its arguments, and as what each is checked. A
literal argument is checked without the drops that its build makes, which
come once the call reads its arguments. The literal that a subscript
assignment assigns stands instead, as the value of a declaration does.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The literal that a wrapped literal argument holds; any other
expression is itself. Elaboration wraps a literal argument with the drops
its build makes (`wrapLiteral`, `MojoGrimoire.Elab.Operands`), and the
checker checks the literal itself, the drops once the operation reads its
arguments (`checkArgLiteralDrops`). -/
def literalArg : Expr → Expr
  | .withDrops inner@(.list ..) _ _ _ => inner
  | e => e

/-- The expression that an argument is checked as: the argument itself
when it is an operand of a literal, which no call reads its arguments
after, and its inner literal otherwise. -/
def argChecked : ArgLoad → Expr → Expr
  | .operand, e => e
  | _, e => literalArg e

/-- How a call of `callee` obtains the argument `e`, with `rest` after it:
as `load` says, unless it is the literal that a subscript assignment
assigns. -/
def argLoadOf (load : ArgLoad) (callee : Name) (rest : List Expr) (e : Expr) : ArgLoad :=
  if setterCallee callee && rest.isEmpty && standingLiteral e then .assigned else load

/-- Whether a literal among the arguments of `callee`, obtained as `load`,
stands: one `assigned`, or one among the elements of a literal that does. -/
def literalStands (callee : Name) (load : ArgLoad) : CheckM Bool := do
  pure ((load matches .assigned) || (elementCallee callee && (← get).standing))

/-- An expression that is no wrapped literal is itself. -/
theorem literalArg_other {e : Expr}
    (notDrops : ∀ inner pre early post, e ≠ .withDrops inner pre early post) :
    literalArg e = e := by
  cases e <;> first | rfl | exact absurd rfl (notDrops _ _ _ _)

/-- A place argument is checked as it is. -/
theorem argChecked_place (load : ArgLoad) (p : Place) : argChecked load (.place p) = .place p := by
  cases load <;> rfl

/-- An argument that is no wrapped literal is checked as it is. -/
theorem argChecked_other {load : ArgLoad} {e : Expr}
    (notDrops : ∀ inner pre early post, e ≠ .withDrops inner pre early post) :
    argChecked load e = e := by
  cases load with
  | operand => rfl
  | call => exact literalArg_other notDrops
  | assigned => exact literalArg_other notDrops
  | value => exact literalArg_other notDrops

/-- Checking a wrapped argument as its literal makes no expression larger. -/
theorem sizeOf_literalArg_le (e : Expr) : sizeOf (literalArg e) ≤ sizeOf e := by
  cases e with
  | withDrops inner pre early post =>
    cases inner with
    | list t es => simp [literalArg]; omega
    | _ => simp [literalArg]
  | _ => simp [literalArg]

theorem sizeOf_argChecked_le (load : ArgLoad) (e : Expr) : sizeOf (argChecked load e) ≤ sizeOf e := by
  cases load with
  | operand => exact Nat.le_refl _
  | call => exact sizeOf_literalArg_le e
  | assigned => exact sizeOf_literalArg_le e
  | value => exact sizeOf_literalArg_le e

end MojoGrimoire.Check
