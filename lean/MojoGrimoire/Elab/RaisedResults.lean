import MojoGrimoire.Elab.SilentMoves

/-!
Where the value of a call that may raise is built (#1594, #1593,
`tests/sweep/silent-moves/README.md`).

A call that may raise builds its value elsewhere, and the value then moves into the
variable that takes it. The move is not made when something after the declaration, in the
same block, names or assigns the variable in line: outside a branch and a loop, and not on
the right side of an `and` or `or`. What stands between does not matter, nor how the
variable is used. When nothing does, the value moves, and dies there if nothing names the
variable at all.

This is about the first value of a variable. One that replaces another value always
moves in.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Whether `e` names the variable `y` where every way through `e` comes. A conditional that
chooses between two places finds both. -/
def inLine (y : Name) : Expr → Bool
  | .binary op a b => inLine y a || !(op matches .and | .or) && inLine y b
  | .unary _ a | .withDrops a _ _ _ => inLine y a
  | .temp z a => z == y || inLine y a
  | .call _ es | .list _ es | .listInit _ es => inLineArgs y es
  | .method p _ es => placeMentions y p != 0 || inLineArgs y es
  | .callValue _ c es => inLine y c || inLineArgs y es
  | e => exprMentions y e != 0

/-- Whether one of `es` names the variable `y` so (`inLine`). -/
def inLineArgs (y : Name) : List Expr → Bool
  | [] => false
  | e :: es => inLine y e || inLineArgs y es
end

/-- Whether one of the statements `rest` that follow the declaration of the variable `y` names or
assigns it in line: not only in a branch, in a loop or in what such a statement evaluates more
or less than once. -/
def livesInLine (y : Name) (rest : List Stmt) : Bool :=
  rest.any fun
    | .decl _ _ (some e) | .refDecl _ e | .expr e | .discard e | .ret (some e) | .ifElse e _ _ => inLine y e
    | .assign p e => placeMentions y p != 0 || inLine y e
    | .print es => inLineArgs y es
    | _ => false

/-- Whether the call `e` may raise and gives a value, not a reference, that a struct of
the program may see move. -/
def raisesValue (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  raisesResult prog e && !copiesFrom prog env e

/-- The value `e` of the declaration of the variable `y` before the statements `rest`, with
the move that a call which may raise leaves to it. -/
def declaredRaised (prog : Program) (env : TyEnv) (y : Name) (e : Expr) (rest : List Stmt) : Expr :=
  if declaresInit prog false && !isTempName y && raisesValue prog env e && !livesInLine y rest then movedIn e else e

/-- The statements `rest` after `y` is declared with no value, whose first value a call that may raise
builds in place, if something names `y` in line from there. -/
def lateRaised (prog : Program) (env : TyEnv) (y : Name) : List Stmt → List Stmt
  | .assign (.var z) e :: rest =>
    if z == y then .assign (.var z) (if raisesValue prog env e && livesInLine y rest then builtIn e else e) :: rest
    else .assign (.var z) e :: lateRaised prog env y rest
  | .decl z t e :: rest => .decl z t e :: lateRaised prog ((z, t) :: env) y rest
  | s :: rest => if fillsStmt y s then s :: rest else s :: lateRaised prog env y rest
  | [] => []

theorem stripExpr_declaredRaised (prog : Program) (env : TyEnv) (y : Name) (e : Expr) (rest : List Stmt) :
    stripExpr (declaredRaised prog env y e rest) = stripExpr e := by
  unfold declaredRaised
  split <;> simp [movedIn, stripExpr]

/-- Building a late value in place changes nothing that erasing the drops leaves. -/
theorem stripBlock_lateRaised (prog : Program) (env : TyEnv) (y : Name) (rest : List Stmt) :
    stripBlock (lateRaised prog env y rest) = stripBlock rest := by
  induction rest generalizing env with
  | nil => rfl
  | cons s rest ih =>
    unfold lateRaised
    split
    · rename_i h
      cases h
      split
      · split <;> simp [stripBlock, stripStmt, builtIn, movedIn, stripExpr]
      · simp [stripBlock, ih]
    · rename_i h
      cases h
      simp [stripBlock, ih]
    · rename_i h
      cases h
      split
      · rfl
      · simp [stripBlock, ih]
    · rename_i h
      cases h

end MojoGrimoire.Elab
