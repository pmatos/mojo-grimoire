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

/-- Whether the value `e` of a hidden variable, read late when `late` holds,
is a list literal, whose elements are read only when it is made (#1225). -/
def lateList (late : Bool) (e : Expr) : Bool :=
  late && literalArg e matches .list ..

/-- The element of an `Int` read late (`MojoGrimoire.Elab.markLate`) with
the getter in its index bare of its drops: passed `mut`, the call reads the
index again once it is done, and its drops come only then (`backDrops`,
#1582). Any other expression is itself. -/
def elemArg : Expr → Expr
  | .withDrops (.place (.index q (.withDrops g@(.call ..) _ _ _))) pre early post =>
    .withDrops (.place (.index q g)) pre early post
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

/-- Checking an element of an `Int` with its index bare makes no expression
larger. -/
theorem sizeOf_elemArg_le (e : Expr) : sizeOf (elemArg e) ≤ sizeOf e := by
  unfold elemArg
  split
  · simp only [Expr.withDrops.sizeOf_spec, Expr.place.sizeOf_spec, Place.index.sizeOf_spec]
    omega
  · exact Nat.le_refl _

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

/-- The argument `e` as a call passes it to `prm`: passed `mut`, an element
of an `Int` with its index bare (`elemArg`). -/
def passedArg (prm : Param) (e : Expr) : Expr :=
  if prm.conv == .mutable then elemArg e else e

/-- The argument as it is passed is no larger. -/
theorem sizeOf_passedArg_le (prm : Param) (e : Expr) : sizeOf (passedArg prm e) ≤ sizeOf e := by
  unfold passedArg
  split
  · exact sizeOf_elemArg_le e
  · exact Nat.le_refl _

/-- A pair whose first part is no larger and whose second is smaller comes
first. -/
theorem lex_of_le {a b m n : Nat} (h : a ≤ b) (k : m < n) :
    Prod.Lex (· < ·) (· < ·) (a, m) (b, n) := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact Prod.Lex.left _ _ h
  · subst h; exact Prod.Lex.right _ k

/-- The type of an operand, the call of `f`, before the operation is matched, by
`check`. For a subscript read late (`lateGetter`), unless it is read `atOnce`, what
its match makes in the tier of copies (`copyTier`) waits for the match of
the operation that takes it, after its arguments are typed by `args` (#1398). That it raises where
nothing may is no error yet (`owed`). -/
def typeGetter (prog : Program) (f : Name) (atOnce : Bool) (args : CheckM Unit)
    (check : CheckM Ty) : CheckM Ty := do
  unless lateGetter prog f do return ← check
  let s ← get
  modify ({ · with slotted := true })
  let t ← if !atOnce && s.copyChecks then do args; withoutCopies check else check
  modify ({ · with slotted := s.slotted, owed := s.owed })
  pure t

end MojoGrimoire.Check
