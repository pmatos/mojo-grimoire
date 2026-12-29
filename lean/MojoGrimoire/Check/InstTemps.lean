import MojoGrimoire.Check.Block
import MojoGrimoire.Check.Reach
import MojoGrimoire.Check.Traits

/-!
The calls that instantiation reaches through the destruction of unnamed
results. Named values have separate drop statements in the explicit body.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Records the destruction of an unnamed result, such as a discarded
constructor call or a temporary argument borrowed by a call. Locating
a place or a reference result does not create a temporary. -/
def instTemporary (prog : Program) (e : Expr) : CheckM Unit := do
  if e matches .place _ then return
  if ← returnsRef prog e then return
  let result ← match e with
    | .callValue (.fn _ r _) .. => pure (some r)
    | _ => operandTy prog e
  if let some d := result.bind (destructorOf prog) then
    instRecord (.call d)

/-- The wrapper of a function converted from a read parameter to a
`var` one destroys that argument after the call (#418). Its declaration
still borrows the value. Only a function name can make this conversion. -/
def instConversion (prog : Program) (target : Ty) (e : Expr) : CheckM Unit := do
  let .funRef f := e | return
  let .fn ps _ _ := target | return
  let some fd := findFun prog f | return
  for (p, arg) in ((fnParamList ps).zip (funSig fd false).params).reverse do
    if p.conv == .owned && arg.conv == .read then
      if let some d := destructorOf prog p.ty then instRecord (.call d)

/-- Records the destructions of a call's borrowed temporaries, the last
made first. A parameter passed by ownership has its own destruction
sites in the called body. -/
def instBorrowed (prog : Program) (ps : List Param) (args : List Expr) : CheckM Unit := do
  for (p, arg) in (ps.zip args).reverse do
    instConversion prog p.ty arg
    if p.conv != .owned then instTemporary prog arg

mutual
/-- Temporary arguments destroyed inside an expression. The explicit drops
of named values are separate (`withDropStmt`). A search also calls
the comparison of its elements before destroying its argument (#194). -/
def instExprTemps (prog : Program) : Expr → CheckM Unit
  | .call f args => do
    instArgTemps prog args
    match callSig prog f with
    | .ok sig => instBorrowed prog sig.params args
    | .error _ => args.reverse.forM (instTemporary prog)
  | .funRef _ => pure ()
  | .callValue t c args => do
    instExprTemps prog c
    instArgTemps prog args
    if let .fn ps _ _ := t then instBorrowed prog (fnParamList ps) args
  | .method p m args => do
    instPlaceTemps prog p
    instArgTemps prog args
    let t ← placeTy prog p
    if (listInitElem t m).isSome then args.reverse.forM (instTemporary prog)
    if let .ok sig := methodSig prog t m args.length then
      for event in (searchEvents prog m t).reverse do instRecord event
      instBorrowed prog sig.params args
  | .binary op a b => do
    instExprTemps prog a
    unless shortCircuit op a do instExprTemps prog b
  | .unary _ a | .temp _ a | .withDrops a _ _ _ => instExprTemps prog a
  | .place p | .transfer p | .copy p => instPlaceTemps prog p
  | .list t args => do
    instArgTemps prog args
    match t with
    | .list u | .array u _ => args.forM (instConversion prog u)
    | _ => pure ()
  | .listInit _ args => do
    instArgTemps prog args
    args.reverse.forM (instTemporary prog)
  | .int _ | .num _ | .bool _ | .str _ => pure ()

/-- Temporary arguments destroyed while computing a list of operands. -/
def instArgTemps (prog : Program) : List Expr → CheckM Unit
  | [] => pure ()
  | a :: args => do instExprTemps prog a; instArgTemps prog args

/-- Temporary arguments destroyed while computing a subscript. -/
def instPlaceTemps (prog : Program) : Place → CheckM Unit
  | .var _ => pure ()
  | .field p _ | .transferred p => instPlaceTemps prog p
  | .index p i => do instPlaceTemps prog p; instExprTemps prog i
  | .deref _ e => instExprTemps prog e
end

/-- The unnamed results destroyed by a simple statement, including
the result of a discard after the temporaries of its expression. -/
def instStmtTemps (prog : Program) (fd : FunDecl) : Stmt → CheckM Unit
  | .decl x t (some e) => do
    instExprTemps prog e
    instConversion prog t e
    if x == "_" then instTemporary prog e
  | .expr e | .discard e => do
    instExprTemps prog e
    instTemporary prog e
  | .refDecl _ e => instExprTemps prog e
  | .ret (some e) => do
    instExprTemps prog e
    instConversion prog fd.result e
  | .assign p e => do
    instPlaceTemps prog p
    instExprTemps prog e
    if e matches .funRef _ then instConversion prog (← placeTy prog p) e
  | .print args => do
    instArgTemps prog args
    args.reverse.forM (instTemporary prog)
  | _ => pure ()

end MojoGrimoire.Check
