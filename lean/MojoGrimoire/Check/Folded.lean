import MojoGrimoire.Check.Methods

/-!
Constant tests (#346). The compiler folds a test whose value it knows from
literals alone, such as `True`, `1`, `not 0` or `1 < 2`. A branch or an
operand that such a test rules out makes no call that is instantiated, and it
reaches no body in another file. What it rules out of the paths of a body is
decided by a narrower reading (`MojoGrimoire.Check.canTake`). Integer literal
expressions are computed at full precision, and narrowed to an `Int` where the
compiler does so (#433).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a walk of an expression finds (`Expr.folding`): its value when it
is an integer literal expression, at full precision (`int`, the value the
compiler and the model both compute), and its truth value when it is a
constant test. -/
structure Folding where
  int : Option Int := none
  test : Option Bool := none

/-- The truth value of the comparison `op` of two values, `x` and `y`. -/
def comparison (op : BinOp) (x y : Int) : Bool :=
  match op with
  | .lt => decide (x < y) | .le => decide (x ≤ y) | .gt => decide (x > y)
  | .ge => decide (x ≥ y) | .eq => x == y | _ => x != y

/-- The folding of the binary operation `op` of operands whose foldings
are `a` and `b`. Arithmetic on integer literals has a value, true when
it is not zero; a comparison of two integer literal expressions, or of
two constant tests, `False` first, is a constant test; `and` and `or`
are when their left operand decides, or both are constant. -/
def Folding.binary (op : BinOp) (a b : Folding) : Folding :=
  match op.arith with
  | some f =>
    let k := a.int.bind fun x => b.int.map (f x)
    ⟨k, k.map (· != 0)⟩
  | none =>
    if op == .and || op == .or then
      { test := if a.test == some (op == .or) then a.test else a.test.bind fun _ => b.test }
    else
      let bit (t : Bool) : Int := if t then 1 else 0
      let ints := a.int.bind fun x => b.int.map (comparison op x)
      let tests := a.test.bind fun x => b.test.map fun y => comparison op (bit x) (bit y)
      { test := ints <|> tests }

/-- The folding of the expression `e`: a `Bool` literal, an integer literal
expression, and `not`, `truth`, `and`, `or` and comparisons of constant tests
are constant tests. It takes a few more shapes as constant than the compiler
folds, such as `1 and 2`. -/
def Expr.folding : Expr → Folding
  | .int k => ⟨some k, some (k != 0)⟩
  | .bool b => { test := some b }
  | .unary op a =>
    let r := Expr.folding a
    match op with
    | .neg =>
      let k := r.int.map (- ·)
      ⟨k, k.map (· != 0)⟩
    | .not => { test := r.test.map (!·) }
    | .truth => { test := r.test }
    | .pos => ⟨r.int, r.int.map (· != 0)⟩
    | .invert | .cast _ => {}
  | .binary op a b => (Expr.folding a).binary op (Expr.folding b)
  | .withDrops a _ _ _ | .temp _ a => Expr.folding a
  | _ => {}

end MojoGrimoire.Check
