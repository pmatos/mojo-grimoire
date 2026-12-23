import MojoGrimoire.Check.Methods

/-!
Constant tests, and the code they make dead (#346). The compiler folds a
test whose value it knows from literals alone, such as `True`, `1`,
`not 0` or `1 < 2`, and code that the test makes dead is no use of the
values it names: such a value dies right after its last use elsewhere,
earlier than the model destroys it. The pin holds this for `Bool` tests
too, which the model has run since before #187, and #346 waits for
Modular's answer on whether such code is meant to be checked at all.
Before #187, the checker rejected a function that tested an `Int` or a
list, as `typeMismatch`, or as `implicitCopy` when the test copied a list
place. A program that holds a constant test that makes code dead
(`programFolds`) and that the checker otherwise accepts is now rejected as
`typeMismatch` at its first such test, by a check of its bodies that
rejects it (`rejectFolded`, `MojoGrimoire.Check.checkProgram`), so that
no program it rejected runs with an order of destruction that the pin
does not print. A program that the checker rejects otherwise gets its own
first error, as on the pin. Integer literal expressions are no
divergence: the model computes them at full precision and narrows them to
an `Int` where the compiler does (#433), so only the dead code of #346
keeps a program rejected here.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a walk of an expression finds (`Expr.folding`): its value when it
is an integer literal expression, at full precision (`int`, the value the
compiler and the model both compute); its truth value when it is a
constant test; and whether it holds code that a constant test makes dead
(`folds`). -/
structure Folding where
  int : Option Int
  test : Option Bool
  folds : Bool

/-- Whether the folding `r` holds code that a constant test makes dead
(`folds`), once it is used whole: not as an operand of arithmetic on
literals. -/
def Folding.used (r : Folding) : Bool := r.folds

/-- The truth value of the comparison `op` of two values, `x` and `y`. -/
def comparison (op : BinOp) (x y : Int) : Bool :=
  match op with
  | .lt => decide (x < y) | .le => decide (x ≤ y) | .gt => decide (x > y)
  | .ge => decide (x ≥ y) | .eq => x == y | _ => x != y

/-- The folding of the binary operation `op` of operands whose foldings
are `a` and `b`. Arithmetic on integer literals has a value, true when
it is not zero; a comparison of two integer literal expressions, or of
two constant tests, `False` first, is a constant test; `and` and `or`
are when their left operand decides, or both are constant, and make
their right operand dead when that is no constant test. -/
def Folding.binary (op : BinOp) (a b : Folding) : Folding :=
  let inner := a.used || b.used
  match op.arith with
  | some f =>
    let k := a.int.bind fun x => b.int.map (f x)
    ⟨k, k.map (· != 0), if k.isSome then a.folds || b.folds else inner⟩
  | none =>
    if op == .and || op == .or then
      let decides := a.test == some (op == .or)
      ⟨none, if decides then a.test else a.test.bind fun _ => b.test,
        inner || decides && b.test.isNone⟩
    else
      let bit (t : Bool) : Int := if t then 1 else 0
      let ints := a.int.bind fun x => b.int.map (comparison op x)
      let tests := a.test.bind fun x => b.test.map fun y => comparison op (bit x) (bit y)
      ⟨none, ints <|> tests, inner⟩

mutual
/-- The folding of the expression `e`, found in one walk of it: a `Bool`
literal, an integer literal expression, and `not`, `truth`, `and`, `or`
and comparisons of constant tests are constant tests. It takes more
shapes as constant than the compiler folds, such as `1 and 2`, which
only makes `rejectFolded` reject more of what the checker rejected
before #187. -/
def Expr.folding : Expr → Folding
  | .int k => ⟨some k, some (k != 0), false⟩
  | .bool b => ⟨none, some b, false⟩
  | .unary op a =>
    let r := Expr.folding a
    match op with
    | .neg =>
      let k := r.int.map (- ·)
      ⟨k, k.map (· != 0), r.folds⟩
    | .not => ⟨none, r.test.map (!·), r.used⟩
    | .truth => ⟨none, r.test, r.used⟩
    | .pos => ⟨r.int, r.int.map (· != 0), r.folds⟩
    | .invert | .cast _ => ⟨none, none, r.used⟩
  | .binary op a b => (Expr.folding a).binary op (Expr.folding b)
  | .withDrops a _ _ _ | .temp _ a => Expr.folding a
  | .call _ es | .list _ es | .listInit _ es => ⟨none, none, Expr.listFolds es⟩
  | .method p _ es => ⟨none, none, Place.folds p || Expr.listFolds es⟩
  | .place p | .transfer p | .copy p => ⟨none, none, Place.folds p⟩
  | .num _ | .str _ | .funRef _ => ⟨none, none, false⟩
  | .callValue _ c es => ⟨none, none, (Expr.folding c).used || Expr.listFolds es⟩

/-- Whether one of the expressions `es` holds dead code
(`Folding.used`). -/
def Expr.listFolds : List Expr → Bool
  | [] => false
  | e :: es => (Expr.folding e).used || Expr.listFolds es

/-- Whether an index of the place `p` holds one (`Folding.used`). -/
def Place.folds : Place → Bool
  | .var _ => false
  | .field p _ | .transferred p => Place.folds p
  | .index p i => Place.folds p || (Expr.folding i).used
  | .deref _ e => (Expr.folding e).used
end

/-- Whether the condition `c` of an `if` or a loop makes code dead: it is
a constant test, which makes a branch, the body or what follows an
endless loop dead, or holds code that one makes dead. -/
def condFolds (c : Expr) : Bool :=
  let r := Expr.folding c
  r.test.isSome || r.used

mutual
/-- Whether nothing after the statement `s` runs, or perhaps nothing: it
leaves, as does each branch of it, or the first block of a `try` or a
`with`. -/
def Stmt.leaves : Stmt → Bool
  | .ret _ | .loopExit _ | .expr (.call "$raise" _) => true
  | .ifElse c a b => blockLeaves a && (blockLeaves b || c matches .call _ [])
  | _ => false

/-- Whether nothing after the statements `ss` runs, or perhaps nothing
(`Stmt.leaves`). -/
def blockLeaves : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.leaves s || blockLeaves ss
end

mutual
/-- Whether the statement `s` holds a constant test that makes code dead,
in a condition (`condFolds`) or inside an expression (`Expr.folding`). The
test `True` of a branch that has no `else` and goes on to what follows it
makes none dead: the branch is only a scope. -/
def Stmt.folds : Stmt → Bool
  | .decl _ _ (some e) | .refDecl _ e | .expr e | .discard e | .ret (some e) =>
    (Expr.folding e).used
  | .assign p e => Place.folds p || (Expr.folding e).used
  | .print es => Expr.listFolds es
  | .ifElse (.bool true) a [] => blockLeaves a || blockFolds a
  | .ifElse c a b => condFolds c || blockFolds a || blockFolds b
  | .whileLoop c body => condFolds c || blockFolds body
  | .decl _ _ none | .ret none | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => false

/-- Whether one of the statements `ss` holds a constant test that makes
code dead (`Stmt.folds`). -/
def blockFolds : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.folds s || blockFolds ss
end

/-- Whether a body of the program `prog`, a function's, an initializer's,
a method's or a destructor's, holds a constant test that makes code dead
(`blockFolds`). The order of destruction it changes is that of the whole
run, whichever function holds the test of an `Int` or a list. -/
def programFolds (prog : Program) : Bool :=
  prog.funs.any (blockFolds ·.body) || prog.structs.any fun sd =>
    sd.init.any (blockFolds ·.body) || sd.deinit.any blockFolds ||
      sd.methods.any (blockFolds ·.body)

/-- Rejects the test of an `Int` or a list as `typeMismatch`, in a check
of a program that holds a constant test that makes code dead
(`State.folds`, #346): the test of `not`, of a condition, and of `and`
and `or`, once their operands are checked. -/
def rejectFolded : CheckM Unit := do
  if (← get).folds then throw (CheckError.typeMismatch .bool .int)

end MojoGrimoire.Check
