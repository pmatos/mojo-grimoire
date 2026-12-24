import MojoGrimoire.Elab.Temps

/-!
The temporaries that a call that never returns keeps (#1906).

Such a call is followed by a loop without an end that uses each value that
stays (`MojoGrimoire.Parse.useForever`). A temporary stays like a variable
declared where it is made: in the block of its statement, and in the blocks
inside it, until that block ends. So the loop uses, too, the hidden variables
that the statements before it in its block and in those around it have filled
(`keepBlock`). Each temporary whose end shows and that such a call may follow
has one (`MojoGrimoire.Elab.tempBlock`).

Some operands are blocks of their own, whose temporaries die once their value
is known: the right operand of `and` and `or`, and the test of an `elif`. The
test of an `if` belongs to the block around it, also when that is the `else`
block of another `if`, and that of a `while` to each turn of the loop.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- The hidden variables that evaluating `e` fills, whatever its values are. -/
def filledTemps : Expr → List Name
  | .temp x e => x :: filledTemps e
  | .place p | .transfer p | .copy p => filledAt p
  | .call _ es | .list _ es | .listInit _ es => filledAll es
  | .method p _ es => filledAt p ++ filledAll es
  | .callValue _ c es => filledTemps c ++ filledAll es
  | .unary _ a | .withDrops a .. => filledTemps a
  | .binary op a b => filledTemps a ++ (if op == .and || op == .or then [] else filledTemps b)
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => []

/-- The hidden variables that evaluating each of `es` fills. -/
def filledAll : List Expr → List Name
  | [] => []
  | e :: es => filledTemps e ++ filledAll es

/-- The hidden variables that locating the place `p` fills. -/
def filledAt : Place → List Name
  | .var _ => []
  | .field p _ | .transferred p => filledAt p
  | .index p i => filledAt p ++ filledTemps i
  | .deref _ e => filledTemps e
end

/-- The hidden variables that the statement `s` has filled once it is done, or,
of a compound one, its head. -/
def filledBy : Stmt → List Name
  | .decl _ _ (some e) | .refDecl _ e | .expr e | .discard e | .ret (some e) | .ifElse e _ _ | .whileLoop e _ =>
    filledTemps e
  | .assign p e => filledAt p ++ filledTemps e
  | .print es => filledAll es
  | .decl _ _ none | .ret none | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => []

/-- The uses of the hidden variables among `kept`. -/
def useTemps (kept : List Name) : List Stmt :=
  (kept.filter isTempName).map fun x => .discard (.place (.var x))

mutual
/-- The statement `s`, an `elif` when `alone` holds, with the uses of the
hidden variables `kept` in the loops after the calls in it that never return. -/
def keepStmt (alone : Bool) (kept : List Name) : Stmt → Stmt
  | .ifElse c a b =>
    let kept := if alone then kept else filledTemps c ++ kept
    .ifElse c (keepBlock false kept a) (keepBlock (isElif c b) kept b)
  | .whileLoop c body =>
    .whileLoop c (keepBlock false (filledTemps c ++ kept) body ++ (if endsHere body then useTemps kept else []))
  | s => s

/-- The block `b`, an `elif` when `alone` holds, with the uses of `keepStmt`. A
statement fills its hidden variables for those after it, but not one that the
test of an `elif` needs. -/
def keepBlock (alone : Bool) (kept : List Name) : List Stmt → List Stmt
  | [] => []
  | s :: rest => keepStmt alone kept s :: keepBlock alone (match s with
    | .whileLoop .. => kept
    | s => if alone then kept else filledBy s ++ kept) rest
end

/-- The hidden variables of the body `b` of a function in the variables `env`
(`tempBlock`), with the uses that calls that never return make of them. -/
def namedTemps (prog : Program) (env : TyEnv) (b : List Stmt) : List Stmt :=
  match keepsBlock b with
  | true => keepBlock false [] (tempBlock prog env 0 b true).1
  | false => (tempBlock prog env 0 b).1

end MojoGrimoire.Elab
