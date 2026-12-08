import MojoGrimoire.Interp.Args

/-!
The preparation of a call's arguments, in the order that
`MojoGrimoire.Interp.Args` describes.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the call `p.m(e*)` is a comparison method of a sequence: the
method is one of the six comparisons, and the receiver's type is an array or
a list. -/
def seqMethodCall (prog : Program) (env : Env) (p : Place) (m : Name) : Bool :=
  (BinOp.ofMethod m).isSome && (placeTy prog env p).any fun t => t matches .list _ | .array ..

/-- Reads the argument `e` of a comparison method called by name as the
method's `read` parameter reads it: a transfer $`p\hat{}` borrows $`p`,
and any other expression is evaluated to a value (`prepareArg`, #84). The
caller supplies where a place is and how an expression evaluates. -/
def readMethodArg (locate : Place → EvalM Ref) (eval : Expr → EvalM Value) : Expr → EvalM Value
  | .transfer p => do readRef (← locate p)
  | e => eval e

/-- The result of a comparison method called by name on a sequence: the
receiver is read once its operand is evaluated, and the two are compared
(`MojoGrimoire.Interp.listMethodOn`). -/
def seqMethodValue (r : Ref) (locateP : Place → EvalM Ref) (eval : Expr → EvalM Value)
    (m : Name) (args : List Expr) : EvalM Result := do
  let vs ← args.mapM (readMethodArg locateP eval)
  listMethodOn r m vs

/-- Prepare one call argument in evaluation order. A `var` argument that is
a transfer `p^` is moved once every argument has been read, and a `read`,
`ref` or `mut` one borrows `p`, as Mojo borrows a transfer that it does not
need to move. A scalar literal borrowed by the callee is copied when the
pending arguments are loaded. -/
@[inline] def prepareArg (prog : Program) (locate : Place → EvalM Ref)
    (operand : Expr → EvalM Operand) (result copyResult : Expr → EvalM Result)
    (prm : Param) (a : Expr) : EvalM Pending :=
  match prm.conv, a with
  | .owned, .transfer p => pure (.move p)
  | .owned, a@(.withDrops (.list _ _) _ _ _) => do pure (.copy (← operand a))
  | .owned, a => do
    if a matches .place _ then return .copy (← operand a)
    if a matches .list .. then return .copy (← operand a)
    if (lateCall prog a).isSome then return .copy (← operand a)
    return .copy (.ofResult (← copyResult a))
  | _, .transfer p =>
    if passedByValue prog prm then do pure (.load (.loc (← locate p)))
    else do pure (.arg (.place (← locate p)))
  | _, .place p =>
    if passedByValue prog prm then do pure (.load (← operand (.place p)))
    else do pure (.arg (.place (← locate p)))
  | _, .list .int [e] => do
    let o ← operand e
    pure (if passedByValue prog prm then .load o else .literal o none)
  | _, .temp x (.list .int [e]) => do pure (.literal (← operand e) (some x))
  | _, a@(.list _ _) => do
    let o ← operand a
    pure (if passedByValue prog prm then .load o else .temp o)
  | _, a@(.withDrops (.list _ _) _ _ _) => do
    let o ← operand a
    pure (if passedByValue prog prm then .load o else .temp o)
  | _, a => match lateCall prog a with
    | some _ => do
      let o ← operand a
      pure (if passedByValue prog prm then .load o else .temp o)
    | none => do match ← result a with
      | .ref r => if passedByValue prog prm then pure (.load (.loc r)) else pure (.arg (.place r))
      | .value v =>
        if passedByValue prog prm then pure (.arg (.value v))
        else do pure (.arg (.temp (← alloc v)))
