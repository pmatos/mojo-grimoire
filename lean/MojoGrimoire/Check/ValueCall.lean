import MojoGrimoire.Check.Methods
import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Check.GenericLocs
import MojoGrimoire.Check.ForeignKinds

/-!
The checking of functions used as values and of calls of values (#418),
for `MojoGrimoire.Check.Expr`.

A function of the program used as a value has its function type
(`funTy`), and is instantiated where it is named, as a call instantiates
it. Where a value of another function type is expected, it converts to it
when its type does (`nameConverts`, `valueAt`). The call of a value
checks, as an ordinary call does, its callee as its first argument,
passed by value to a `read` parameter of the callee's function type, then
its arguments against the parameters of that type: the callee is read
once the arguments are evaluated, the arguments are passed by the type's
conventions, and the call gives the type's result, a value. A callee of
any other type lacks the method `__call__`. Inference records the
callee's type in the call, and the interpreter passes the arguments as
that type says. A C function takes what a call passes, but for a `String`,
and two calls of one agree on the kinds of values (`foreignEvent`, #1907).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Leaves by the error edge of a `raise` of an error of the type `t`. -/
def leaveRaise (t : Ty) : CheckM Unit := do
  modify fun s => { s with raising := true, errorKind := t }
  leaveEdge
  modify fun s => { s with live := false }

/-- Raises the error of the type `t` that the hidden variable `x` holds
(`throwCall`), once `take` has checked that it moves out. -/
def checkThrow (prog : Program) (t : Ty) (x : Name) (take : CheckM Unit) : CheckM Ty := do
  checkRaises true
  take
  markMoved prog (.var x)
  leaveRaise (errorKind prog t)
  pure .noneType

/-- A message can be made from a writable value, including a literal
string. With no operand, `raise` forwards the current exception. A
`raise` leaves by its error edge once its message is made. The only method of its
name of a value, named without a call, has the error of its own (`referenceError?`). -/
def checkErrorCall (f : Name) (args : List Expr) (message : CheckM Unit) : CheckM Ty := do
  if f == "$raise" then
    checkRaises true
    if args.isEmpty && !(← get).handling then throw .raisingCall
    if let [.funRef m] := args then
      if let some (.unsupportedBoundMethod m) := referenceError? m then throw (.unsupportedBoundMethod m)
  tryCatch message fun
    | .notPrintable t => throw (if f == "$raise" then .typeMismatch (.struct "Error") t else .noMatchingInit t)
    | .typeMismatch .unknown .unknown => throw (.noMatchingInit .unknown)
    | err => throw err
  if f == "$raise" then
    leaveRaise builtinErrorType
  pure (if f == "$raise" then .noneType else .struct "Error")

/-- The callee that the errors and records of the call of a value name:
a hidden name, since no function of the program is found by it. -/
def valueCallee : Name := "%value"

/-- Checks the call, inferred of the type `t`, of the value of `c`, with
the arguments `args`: `callee` checks `c` when `t` is no function type,
`typing` types the arguments before such a callee is rejected, `own`
types the callee's and the arguments' own expressions before an arity
mismatch, and `check` checks the callee and the arguments against the
given parameters, of which there are the first number, for the second
number of operands. -/
def checkValueCall (prog : Program) (asRef late : Bool) (t : Ty) (c : Expr) (args : List Expr)
    (callee : CheckM Ty) (typing own : CheckM Unit)
    (check : List Param → Nat → Nat → CheckM (List (List Place × Nat))) : CheckM Ty := do
  match t with
  | .fn ps r effect =>
    let sig := { fnSig ps r with params := ⟨.read, valueCallee, t⟩ :: fnParamList ps }
    let n := sig.params.length
    -- A C function takes each argument by reference, whatever its type, and a view counts by what it shows.
    let shown := (fnParamList ps).map takesView
    let taken ← if effect == .abiC then ((args.zip shown).filter (!·.2)).flatMapM (fillLoc prog ·.1) else pure []
    let locs := (← locationArgs prog sig.params (c :: args)) ++ taken
    callOrder own (arityMisfit .call valueCallee n (args.length + 1)) locs
      (check sig.params n (args.length + 1)) fun ks => do
        checkRaises t.callRaises (errorKind prog ((ps.raised.filter fun _ => effect == .mayRaise).getD (errorTy prog)))
        if let .funRef x := c then
          if let some f := foreignFunction? x then (foreignEvent prog f (foreignFixed? x) ps r).forM instRecord
        finishCall prog asRef late valueCallee sig (c :: args) ks
  | _ =>
    -- Of several functions or methods none takes arguments in brackets.
    let named (e : CheckError) : CheckError := match e, c with
      | .ambiguousCall f, .place (.index (.var x) _) =>
        if (calleeMethod x).isSome then .noMatchingMethod f else .noMatchingInit (.struct f)
      | .ambiguousCall f, .funRef _ => .noMatchingInit (.struct f)
      | .ambiguousCall m, .place (.index (.field ..) _) => .noMatchingMethod m
      | e, _ => e
    match ← tryCatch callee fun e => if named e == e then throw e else rejectAfter typing (named e) with
    | ct@(.fn ..) => throw (.typeMismatch t ct)
    | ct => rejectAfter typing (.missingMethod ct "__call__")

end MojoGrimoire.Check
