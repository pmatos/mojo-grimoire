import MojoGrimoire.Parse.CopyCalls
import MojoGrimoire.Parse.TargetNames
import MojoGrimoire.Check.BitCopies

/-!
`a or b` and `a and b` on values that are not a `Bool` (#1594, rule 6 of
`tests/sweep/optional/README.md`).

The result is one of the two operands, in a new place. The left one is made and tested.
When it is the result, it moves there, and otherwise it dies before the right one is made,
which moves there. An operand that is a variable is copied instead, unless this is its
last use. So the operation is a conditional, which these functions write: `a or b` is
`h^ if (h := a) else b`, with a hidden variable `h` for a left operand that is no variable.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the expression `e` has an `or` or an `and`. -/
def Expr.joins (e : Expr) : Bool :=
  (Expr.visit (m := StateM Bool) (fun
    | .binary .or .. | .binary .and .. => some do set true; pure (.bool true)
    | _ => none) e).run false |>.2

/-- The operand `e` as an arm of a conditional. A place is marked as a value to give
(`Expr.givenPlace`), for a conditional of two places alone would refer to one of them. -/
def armOf : Expr → Expr
  | .place p => .withDrops (.place p) [] [] []
  | e => e

/-- Whether the place `p` can be found twice: nothing that finds it runs a call. -/
def foundAgain (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ => true
  | .field p _ => foundAgain prog env p
  | .index p i => (i matches .int _ | .place (.var _)) && foundAgain prog env p && !getterSubscript prog env (.index p i)
  | _ => false

/-- The operands of the chain of `or` and `and` that `e` is, such as `a`, `b` and `c` of `a or b and c`. -/
def chainOperands : Expr → List Expr
  | .binary .or a b | .binary .and a b => chainOperands a ++ chainOperands b
  | e => [e]

/-- The chain `e` with what `f` makes of each of its operands (`chainOperands`). -/
def visitOperands (f : Expr → StateM (List (Name × Ty)) Expr) : Expr → StateM (List (Name × Ty)) Expr
  | .binary .or a b => return .binary .or (← visitOperands f a) (← visitOperands f b)
  | .binary .and a b => return .binary .and (← visitOperands f a) (← visitOperands f b)
  | e => f e

/-- The operation `op` on the operands `a` and `b`, `or` or `and`, as a conditional, when its
result is a value whose copies, moves or end a program may see. The hidden variable that
holds the left operand is noted, for it to be declared first. A chain of nothing but `Bool`
values is one at each level, so it stays, and each of its operands is inferred once. The depth
of operations in operands is at most `n`. -/
def TyEnv.eitherValue (prog : Program) (env : TyEnv) : Nat → Expr → Option (StateM (List (Name × Ty)) Expr)
  | 0, _ => none
  | n + 1, .binary op a b => do
    guard (op == .or || op == .and)
    let infer := fun e => (inferExpr prog env .unknown e).2
    if (chainOperands (.binary op a b)).all (infer · == some .bool) then
      return visitOperands (Expr.visit (env.eitherValue prog n)) (.binary op a b)
    let t ← infer (.binary op a b)
    guard (seenMoving t && !trivialType (quietStructs prog.structs) t)
    let u ← infer a
    let held := match a with
      | .place p | .transfer p => foundAgain prog env p
      | _ => true
    guard (held && !env.refResult prog a)
    -- Where a variable cannot be copied, the errors of both operands come before that one.
    let copied := fun e => e matches .place _
    guard (!(copied a || copied b) || copyingOf prog u == .implicit)
    some do
      let a ← Expr.visit (env.eitherValue prog n) a
      let b ← Expr.visit (env.eitherValue prog n) b
      let (test, left) ← match a with
        | .place p | .transfer p => pure (.place p, armOf a)
        | a => do
          let h := condMark ++ "either" ++ toString (env.vars.length + (← get).length)
          modify (· ++ [(h, u)])
          pure (.call assignCall [.place (.var h), a], .transfer (.var h))
      let right := armOf b
      pure (.call condCall (if op == .or then [test, left, right] else [test, right, left]))
  | _, _ => none

/-- The left operand of the `or` or `and` that `e` starts with, when it is a call that returns a reference, and what `e` is
with another expression in its place. The result is a copy of what the reference refers to, which lives on. -/
def TyEnv.referredFirst (prog : Program) (env : TyEnv) : Expr → Option (Expr × (Expr → Expr))
  | .binary op a b => do
    guard (op == .or || op == .and)
    if let some (r, put) := env.referredFirst prog a then return (r, fun x => .binary op (put x) b)
    -- The type is asked for last: it reads all of the operand, once more at each level of a nested one.
    guard ((match a with | .call _ es | .method _ _ es => es | _ => []).all fun e => e matches .place (.var _) | .int _)
    guard (env.refResult prog a)
    let t ← (inferExpr prog env .unknown a).2
    guard (seenMoving t && !trivialType (quietStructs prog.structs) t)
    return (a, fun x => .binary op x b)
  | .call f (e :: es) => do
    guard (operandTurns f).isEmpty
    let (r, put) ← env.referredFirst prog e
    return (r, fun x => .call f (put x :: es))
  | _ => none

/-- `TyEnv.referredFirst` for what the statement `s` evaluates first. -/
def TyEnv.referredIn (prog : Program) (env : TyEnv) (s : Stmt) : Option (Expr × (Expr → Stmt)) :=
  let first (e : Expr) (put : Expr → Stmt) := (env.referredFirst prog e).map fun (r, f) => (r, put ∘ f)
  match s with
  | .decl x t (some e) => first e fun e => .decl x t (some e)
  | .assign p e => if p.isPath then first e (.assign p) else none
  | .expr e => first e .expr
  | .discard e => first e .discard
  | .ret (some e) => first e fun e => .ret (some e)
  | .print (e :: es) => first e fun e => .print (e :: es)
  | _ => none

/-- The deepest `or` or `and` in the operands of another that is a conditional. -/
def eitherDepth : Nat := 16

/-- The declarations of the hidden variables `hs`, which have no value yet. -/
def heldDecls (hs : List (Name × Ty)) : List Stmt := hs.map fun (h, u) => .decl h u none

/-- The expression `e` with each `or` and `and` that gives one of its operands as a conditional
(`TyEnv.eitherValue`), and the declarations of what holds their left operands. -/
def TyEnv.eitherIn (prog : Program) (env : TyEnv) (e : Expr) : List Stmt × Expr :=
  if !Expr.joins e then ([], e) else
  let (e, hs) := (Expr.visit (env.eitherValue prog eitherDepth) e).run []
  (heldDecls hs, e)

/-- The statement `s`, which holds no block, with its expressions as `TyEnv.eitherIn` gives them. -/
def TyEnv.eitherInStmt (prog : Program) (env : TyEnv) (s : Stmt) : List Stmt × Stmt :=
  if !((Stmt.visit (m := StateM Bool) (fun e => some do (if Expr.joins e then set true else pure ()); pure e) s).run false).2 then ([], s) else
  let (s, hs) := (Stmt.visit (env.eitherValue prog eitherDepth) s).run []
  (heldDecls hs, s)

end MojoGrimoire.Parse
