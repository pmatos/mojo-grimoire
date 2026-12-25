import MojoGrimoire.Core.Syntax

/-!
Chained comparisons, `a < b < c` (#1819), and what chained assignments ask of
the types (#1600).

A chain is a call of a callee that no program can name, until its operands
are evaluated one after another. Its first argument is the first comparison,
`a < b`, and each later one is a comparison whose left operand is a name that
stands for the operand before it.
-/

namespace MojoGrimoire.Core

/-- The callee of a chain, whose arguments are its comparisons. -/
def chainCall : Name := "$chain"

/-- The left operand of every comparison of a chain but the first: the right
operand of the one before it. -/
def chainMiddle : Name := "$middle"

/-- The callee that stands for the value of a chain whose comparisons do not
give one type that is passed by value. -/
def chainMisfit : Name := "$chainmisfit"

/-- The comparisons `links` of a chain after the first, joined to `e` by `and`,
where `middle` is the last operand of `e`. -/
def joinLinks (e middle : Expr) : List Expr → Expr
  | [] => e
  | .binary op _ b :: links => .binary .and e (joinLinks (.binary op middle b) b links)
  | .call f [_, b] :: links => .binary .and e (joinLinks (.call f [middle, b]) b links)
  | _ => e

/-- The condition with each chain in it as its comparisons joined by `and`,
`a < b and b < c`. Only the value of a chain is the same: this evaluates `b`
twice. -/
def joinChains : Expr → Expr
  | .unary .not a => .unary .not (joinChains a)
  | .binary .and a b => .binary .and (joinChains a) (joinChains b)
  | .binary .or a b => .binary .or (joinChains a) (joinChains b)
  | .call "$chain" (.binary op a b :: links) => joinLinks (.binary op a b) b links
  | e => e

/-- The callee, in a chain of assignments, that gives the value of an element that was just assigned. -/
def storedCall : Name := "$stored"

/-- The callee that asks whether a place can change, and evaluates it. -/
def mutableCall : Name := "$mutable"

/-- The callee that stands for `var` or `ref` between two operands, where the
grammar has an operator that no type has. -/
def noOperator : Name := "$operator"

end MojoGrimoire.Core
