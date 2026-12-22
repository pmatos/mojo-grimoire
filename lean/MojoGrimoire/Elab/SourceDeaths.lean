import MojoGrimoire.Elab.Return
import MojoGrimoire.Elab.Strip

/-!
Where the source of a copied part dies among the arguments of an operation.

An operation copies the arguments that its owning parameters take one after
the other, `f(a[0], b[0])`. A variable whose last use is one of those
copies dies right after it, before the next argument is copied. The
variable whose part is borrowed, or read by value, still lives until every
argument is read.

Elaboration has already put the death of every such variable once the
operands are read. `settleArgs` takes those that belong to one copy to that
copy, `dyingAfter p ds`: the part `p`, copied in its turn, and then the
death of `ds`.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- How many times the variable `x` is the root of a place in `p`. -/
def placeMentions (x : Name) : Place → Nat
  | .var y => if x == y then 1 else 0
  | .field p _ | .transferred p => placeMentions x p
  | .index p i => placeMentions x p + exprMentions x i
  | .deref _ e => exprMentions x e

/-- How many times the variable `x` is the root of a place in `e`. -/
def exprMentions (x : Name) : Expr → Nat
  | .place p | .transfer p | .copy p => placeMentions x p
  | .call _ es | .list _ es | .listInit _ es => exprsMentions x es
  | .method p _ es => placeMentions x p + exprsMentions x es
  | .callValue _ c es => exprMentions x c + exprsMentions x es
  | .unary _ a | .temp _ a | .withDrops a _ _ _ => exprMentions x a
  | .binary _ a b => exprMentions x a + exprMentions x b
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => 0

/-- How many times the variable `x` is the root of a place in `es`. -/
def exprsMentions (x : Name) : List Expr → Nat
  | [] => 0
  | e :: es => exprMentions x e + exprsMentions x es
end

/-- Whether the parameter `prm` owns what it is given. -/
def owns (prm : Param) : Bool := prm.conv == .owned || prm.conv == .deinit

/-- Whether the operand `e` is a value made before the operation reads the
places among its operands: a literal, an operator's result, or a call that
returns no reference and is no subscript read late. -/
def madeBefore (prog : Program) : Expr → Bool
  | .withDrops e .. => madeBefore prog e
  | .call f _ => !lateGetter prog f && (callSig prog f).toOption.any (·.origin.isNone)
  | .list .. | .binary .. | .unary .. => true
  | _ => false

mutual
/-- Whether the operand `e` holds no part of the variable `x` once the
operands are evaluated: its value is made by then, or it reads variables
other than `x`, none of them a reference, which `env` does not hold. -/
def clearOf (prog : Program) (env : TyEnv) (x : Name) : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ | .binary .. | .unary .. => true
  | .place p | .transfer p => placeMentions x p == 0 && (env.lookup (rootOf p)).isSome
  | .call f _ => madeBefore prog (.call f [])
  | .list _ es => allClearOf prog env x es
  | .withDrops e .. => clearOf prog env x e
  | _ => false

/-- Whether none of the operands `es` holds a part of `x` (`clearOf`). -/
def allClearOf (prog : Program) (env : TyEnv) (x : Name) : List Expr → Bool
  | [] => true
  | e :: es => clearOf prog env x e && allClearOf prog env x es
end

/-- The variable of which the argument `a` copies the whole or a part into
`prm`, which owns it. -/
def copiedPart (prm : Param) : Expr → Option Name
  | .place p => if owns prm then some (rootOf p) else none
  | _ => none

/-- The variables among `deaths` of which none of the operands `es` holds a
part. -/
def foreignDeaths (prog : Program) (env : TyEnv) (es : List Expr) (deaths : List Place) : List Place :=
  deaths.filter fun q => match q with
    | .var x => allClearOf prog env x es
    | _ => false

mutual
/-- The variables that die once the operands of the operand `e`, a literal or
a subscript read late, are read, at any depth, though none of them holds a
part of the variable: an operand before `e` is the last to read it. -/
def earlierDeaths (prog : Program) (env : TyEnv) : Expr → List Place
  | .withDrops (.list _ es) pre _ _ => foreignDeaths prog env es (earlierDeathsOf prog env es ++ pre)
  | .withDrops (.call f es) pre _ _ =>
    if lateGetter prog f then foreignDeaths prog env es (earlierDeathsOf prog env es ++ pre) else []
  | .list _ es => foreignDeaths prog env es (earlierDeathsOf prog env es)
  | _ => []

/-- `earlierDeaths` of each of `es`. -/
def earlierDeathsOf (prog : Program) (env : TyEnv) : List Expr → List Place
  | [] => []
  | e :: es => earlierDeaths prog env e ++ earlierDeathsOf prog env es
end

/-- The arguments `args` of an operation passed to `params`, which destroys
`pre` once they are read: each copy of a part of a variable of `pre` that no
later argument, and none read by value, holds a part of, destroys that
variable itself (`dyingAfter`). `read` says whether an argument before these
is read once the copies are made, and holds a part of a variable. Gives the
arguments and what is left of `pre`. -/
def settleFrom (prog : Program) (env : TyEnv) (read : Name → Bool) (pre : List Place) :
    List Param → List Expr → List Expr × List Place
  | prm :: prms, a :: args =>
    let held := fun x => read x || !(owns prm || clearOf prog env x a)
    let rest := settleFrom prog env held pre prms args
    match a, copiedPart prm a with
    | .place p, some x =>
      if pre.contains (.var x) && !read x && allClearOf prog env x args then
        (dyingAfter p [.var x] :: rest.1, rest.2.filter (· != .var x))
      else (a :: rest.1, rest.2)
    | a, _ => (a :: rest.1, rest.2)
  | _, args => (args, pre)

/-- Settling the deaths leaves the arguments that erasing the drops leaves. -/
theorem stripExprs_settleFrom (prog : Program) (env : TyEnv) (read : Name → Bool) (pre : List Place) :
    ∀ (prms : List Param) (args : List Expr),
      stripExprs (settleFrom prog env read pre prms args).1 = stripExprs args
  | [], _ => rfl
  | _ :: _, [] => rfl
  | prm :: prms, a :: args => by
    have ih := stripExprs_settleFrom prog env
      (fun x => read x || !(owns prm || clearOf prog env x a)) pre prms args
    simp only [settleFrom]
    split
    · split <;> simp only [dyingAfter, stripExprs, stripExpr, ih]
    · simp only [stripExprs, ih]

end MojoGrimoire.Elab
