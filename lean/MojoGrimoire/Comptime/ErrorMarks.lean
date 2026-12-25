import MojoGrimoire.Comptime.PartsRead
import MojoGrimoire.Comptime.TraitDefaults
import MojoGrimoire.Comptime.FunctionTraits

/-!
The errors that a body can raise by its text, and not in the copy of it that runs
(#1918).

The errors in the body of a `try` are those that its text can raise
(`tests/sweep/typed-errors/README.md`). A branch of a `comptime if` that is not
chosen is part of that text. And a call of what the bound of a type parameter
asks for raises what the bound says, also when the function given raises nothing.
The program that runs has neither. So a mark (`mayRaiseCall`) before the
statement keeps the types of these errors for inference, which drops it with the
`try`.

A call of a function, an initializer or a method with parameters in brackets in a branch that
is not chosen leaves no mark.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

mutual
/-- The calls that reaching the place `p` makes, in the order of the text. -/
def Place.callsMade : Place → List Expr
  | .var _ => []
  | .field p _ | .transferred p => Place.callsMade p
  | .index p i => Place.callsMade p ++ Expr.callsMade i
  | .deref _ e => Expr.callsMade e

/-- The calls that evaluating `e` makes, in the order of the text. -/
def Expr.callsMade : Expr → List Expr
  | .place p | .transfer p | .copy p => Place.callsMade p
  | .call f args => Expr.listCallsMade args ++ [.call f args]
  | .method p m args => Place.callsMade p ++ Expr.listCallsMade args ++ [.method p m args]
  | .callValue t c args => Expr.callsMade c ++ Expr.listCallsMade args ++ [.callValue t c args]
  | .unary _ a | .temp _ a | .withDrops a .. => Expr.callsMade a
  | .binary _ a b => Expr.callsMade a ++ Expr.callsMade b
  | .list _ es | .listInit _ es => Expr.listCallsMade es
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => []

/-- The calls that evaluating the expressions `es` makes. -/
def Expr.listCallsMade : List Expr → List Expr
  | [] => []
  | e :: es => Expr.callsMade e ++ Expr.listCallsMade es
end

/-- The calls of the statement `s` that stand in none of its blocks. -/
def Stmt.ownCalls : Stmt → List Expr
  | .decl _ _ e | .ret e => (e.map Expr.callsMade).getD []
  | .refDecl _ e | .expr e | .discard e => Expr.callsMade e
  | .assign p e => Expr.callsMade e ++ Place.callsMade p
  | .print es => Expr.listCallsMade es
  | .ifElse c .. | .whileLoop c _ => Expr.callsMade c
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => []

mutual
/-- The calls of the statement `s` whose errors no `try` in it handles. -/
def Stmt.callsLeft : Stmt → List Expr
  | .ifElse c a b =>
    if c == .call "$try" [] then
      (match a with
        | [.ifElse (.call "$success" []) _ more] => Stmt.blockCallsLeft more
        | _ => []) ++ Stmt.blockCallsLeft b
    else Expr.callsMade c ++ Stmt.blockCallsLeft a ++ Stmt.blockCallsLeft b
  | .whileLoop c b => Expr.callsMade c ++ Stmt.blockCallsLeft b
  | s => Stmt.ownCalls s

/-- The calls of the statements `ss` whose errors no `try` in them handles. -/
def Stmt.blockCallsLeft : List Stmt → List Expr
  | [] => []
  | s :: ss => Stmt.callsLeft s ++ Stmt.blockCallsLeft ss
end

/-- The type of the errors that the bound of a type parameter gives to the call `e`,
in the scope `sc`. -/
def boundError? (sc : Scope) (e : Expr) : M (Option Ty) := do
  let st ← get
  let called (p : Place) : M (Option Ty) := do
    if !sc.callsByBound then return none
    let some (.struct s) ← typeOf sc (.place p) | return none
    let some (.type (.fn ps _ effect)) := sc.names.lookup (calledPrefix ++ s) | return none
    pure (if effect == .mayRaise then plainError? st.source (ps.raised.getD errorType) else none)
  match e with
  | .method p m _ =>
    let some k := st.viaTrait.lookup s!"{st.current} {Print.placeText p}.{m}{boundRaises}" | return none
    pure (((st.source.structs.find? (·.name == k)).bind fun tr => tr.methods.find? (·.name == m)).bind
      (declaredError? st.source))
  | .call f _ => called (.var f)
  | .callValue _ (.place p) _ => called p
  | _ => pure none

/-- The type of the errors that the call `e` raises, which stands in a branch of a
`comptime if` in the scope `sc`. -/
def armError? (sc : Scope) (e : Expr) : M (Option Ty) := do
  let source := (← get).source
  let raisedBy (e : Expr) : M (Option Ty) := do
    match e with
    | .str _ => pure (some errorType)
    | .call f _ => pure (if (source.structs.any (·.name == f)) || f == "Error" then plainError? source (.struct f) else none)
    | .place _ | .transfer _ | .copy _ => pure ((← typeOf sc e).bind (plainError? source))
    | _ => pure none
  match e with
  | .call f args =>
    if f == raiseCallee then return ← match args with
      | [e] => raisedBy e
      | _ => pure none
    if let some fd := source.funs.find? (·.name == f) then
      return if (signature? source f).any (· != {}) then none else declaredError? source fd
    pure (((source.structs.find? (·.name == f)).bind (·.init)).bind (declaredError? source))
  | .method p m _ =>
    let some (.struct s) ← typeOf sc (.place p) | return none
    pure ((((source.structs.find? (·.name == s))).bind (findMethod · m)).bind (declaredError? source))
  | _ => pure none

/-- The marks of the errors of the types `ts`, which the program that runs then has. -/
def errorMarks (r : Reader) (sc : Scope) (ts : List Ty) : M (List Stmt) := do
  if ts.isEmpty then return []
  pure [.expr (.call mayRaiseCall ((← ts.eraseDups.mapM (r.ty sc)).map typeOperand))]

/-- The marks that stand before the statement `s` for the calls by the bound of a type parameter. -/
def boundMarks (r : Reader) (sc : Scope) (s : Stmt) : M (List Stmt) := do
  if !sc.callsByBound && !(← get).viaTrait.any (·.1.endsWith boundRaises) then return []
  errorMarks r sc (← (Stmt.ownCalls s).filterMapM (boundError? sc))

/-- The marks of the branches `arms` of a `comptime if`, in the order of the text, so
that an error of one that is not chosen counts too. -/
def armMarks (r : Reader) (sc : Scope) (arms : List (List Stmt)) : M (List Stmt) := do
  errorMarks r sc (← (arms.flatMap Stmt.blockCallsLeft).filterMapM (armError? sc))

end MojoGrimoire.Comptime
