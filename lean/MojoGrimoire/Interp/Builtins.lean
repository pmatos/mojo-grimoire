import MojoGrimoire.Interp.Loop

/-!
The value that a call of one of the standard library's builtins gives, in
place of the call's own arms in the evaluator: `len` of a value it has a
length for, `range` for a list or a loop and `print`, which writes its arguments' line and gives `None`,
also as a statement.
-/

namespace MojoGrimoire.Interp
open MojoGrimoire.Core

/-- The value that the standard library's `len` gives for the value that
`eval` gives: the length of a list, or one of an `Int`. -/
def lenOf (eval : EvalM Value) : EvalM Value := do
  match ← eval with
  | .list es _ => pure (.int es.length)
  | .int _ | .intLit _ => pure (.int 1)
  | _ => stuck "len of a value that is not a list or an Int"

/-- The current handler keeps the error independently of any name in
the handler. Bare rethrow still works after a nested handler exits. -/
def caughtError (env : Env) : EvalM String := do
  let .error msg ← readRef (← lookupVar env "$exception") | stuck "no current error"
  pure msg

/-- An explicit message is evaluated before the exception leaves the call. -/
def errorMessage (env : Env) (eval : Expr → EvalM Value) (rethrow : Bool) :
    List Expr → EvalM String
  | [] => if rethrow then caughtError env else pure ""
  | args => do
    let parts ← args.mapM fun
      | .str msg => pure msg
      | e => do pure (← eval e).show
    pure (String.join parts)

/-- The result of `len` or `range`, and the two operations on a loop
cursor. Load the arguments before releasing the values last used by the
call. List construction uses fuel to build all elements, a loop snapshots
the same arguments and takes one element at a time. -/
def builtinResult (fuel : Nat) (env : Env) (f : Name) (args : List Expr)
    (lenArg : Expr → EvalM Value) (load : List Param → List Expr → EvalM (List Arg))
    (release : EvalM Unit) : EvalM Result := do
  match f, args with
  | "Error", args | "$raise", args | "$caught", args => do
    let msg ← errorMessage env lenArg (f != "Error") args
    release
    if f == "$raise" then throw (.raised msg)
    pure (.value (.error msg))
  | "len", [a] => do
    let v ← lenOf (lenArg a)
    release
    pure (.value v)
  | "range", args | rangeSnapshot, args => do
    let vs ← load (MojoGrimoire.Check.rangeParams args.length) args
    release
    if f == "range" then pure (.value (← rangeOf fuel vs))
    else pure (.value (rangeCursor (← rangeBounds vs)))
  | rangeMore, [.place (.var x)] | rangeNext, [.place (.var x)] => do
    let v ← rangeStep env x (f == rangeNext)
    release
    pure (.value v)
  | _, _ => stuck s!"unknown function {f}"

/-- The result of a call of the standard library's `print`: it writes its
arguments' line, then destroys and drops what the call's surroundings say,
and gives `None`. -/
def printResult (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (args : List Expr) (drop : EvalM Unit) (finish : EvalM Unit) : EvalM Result := do
  printLine operand load args
  drop
  finish
  pure (.value .none)

/-- A `print` statement writes its arguments' line and keeps the variables. -/
def printStmt (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (env : Env) (args : List Expr) : EvalM Env := do
  printLine operand load args
  pure env

end MojoGrimoire.Interp
