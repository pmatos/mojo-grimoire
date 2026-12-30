import MojoGrimoire.Interp.ForeignTextCalls
import MojoGrimoire.Interp.VectorCalls
import MojoGrimoire.Interp.Loop
import MojoGrimoire.Interp.Pointer
import MojoGrimoire.Interp.String
import MojoGrimoire.Interp.OwnHashers
import MojoGrimoire.Interp.NumberCalls
import MojoGrimoire.Interp.InputCalls
import MojoGrimoire.Interp.TableCalls
import MojoGrimoire.Interp.SystemCalls
import MojoGrimoire.Interp.Turn
import MojoGrimoire.Interp.Written

/-!
The value that a call of one of the standard library's builtins gives, in
place of the call's own arms in the evaluator. These include `len` of a
value it has a length for, range construction and iteration, String
operations and `print`. The latter writes its arguments' line and gives
`None`, also as a statement.
-/

namespace MojoGrimoire.Interp
open MojoGrimoire.Core

/-- Read the argument once. A list or array has a stored size, a view its length,
a number has one lane and a range has a live remaining count. -/
def lenOf (eval : EvalM Value) : EvalM Value := do
  match ← eval with
  | .list es _ => pure (.int es.length)
  | .view _ _ length => pure (.int length)
  | .int _ | .intLit _ | .num _ => pure (.int 1)
  | .struct s fs =>
    if isGather s then return .int fs.length
    let some t := rangeType? (.struct s) | stuck "len of an unsized struct"
    rangeLength t fs
  | _ => stuck "len of an unsized value"

/-- The current handler keeps the error independently of any name in
the handler. Bare rethrow still works after a nested handler exits. -/
def caughtError (env : Env) : EvalM String := do
  let .error msg ← readRef (← lookupVar env "$exception") | stuck "no current error"
  pure msg

/-- The current error and its type. A handler takes it from its hidden variable
at most once (#1918). -/
def currentError (env : Env) : EvalM (Value × Ty) := do
  let some b := env.lookup "$exception" | stuck "no current error"
  pure (← readRef b.ref, b.ty)

/-- An explicit message is evaluated before the exception leaves the call. -/
def errorMessage (env : Env) (eval : Expr → EvalM Value) (rethrow : Bool) :
    List Expr → EvalM String
  | [] => if rethrow then caughtError env else pure ""
  | args => do
    let parts ← args.mapM fun
      | .str msg => pure msg
      | e => do pure (← eval e).show
    pure (String.join parts)

/-- The in-place operator `op` of a number (`MojoGrimoire.Check.numInPlace`,
#1582): its arguments are prepared and loaded, the number it takes `mut`
first, then the values last used are released, and the number's cell is
changed before `finish` stores any temporary back. -/
def numInPlaceResult (op : BinOp) (prepare : EvalM (List Pending))
    (load : List Pending → EvalM (List Arg)) (drop : EvalM Unit)
    (finish : List Pending → EvalM Value → List Arg → EvalM Unit) : EvalM Result := do
  let ps ← prepare
  let args ← load ps
  drop
  let [self, rhs] := args | stuck "an in-place operator with two operands"
  let some r := self.cell | stuck "an in-place operator without a location"
  writeRef r (← binary op (← readRef r) (← rhs.read))
  finish ps (pure .none) args
  pure (.value .none)

/-- The call that takes a value into a hasher (#1770): both are loaded, the
hasher `mut` first, the values last used are released, and the hasher is
changed in its place. One that the program declares is given the value by its own
methods, which `call` runs (`giveHasher`, #2056); a number is one that the program
passes itself if it is `raw`. -/
def hashIntoResult (prog : Program) (call : GetterCall) (raw : Bool) (prepare : EvalM (List Pending)) (load : List Pending → EvalM (List Arg))
    (drop : EvalM Unit) (finish : List Pending → EvalM Value → List Arg → EvalM Unit) : EvalM Result := do
  let ps ← prepare
  let args ← load ps
  let [hasher, value] := args | stuck "a hash without a value"
  let some r := hasher.cell | stuck "a hasher without a location"
  let value ← value.read
  match ← readRef r with
  | .struct s fs =>
    if s != hasherName then
      drop
      giveHasher prog call r s raw value
    else
      let some v := hashInto (.struct s fs) raw (← shownList value) | stuck "a hash of another value"
      drop
      writeRef r v
  | _ => stuck "a value taken into no hasher"
  finish ps (pure .none) args
  pure (.value .none)

/-- The hash of what a hasher, which is only read, has taken: that of one of the
library, or what the `finish` of one of the program gives, which `call` runs. -/
def hashFinishResult (call : GetterCall) (prepare : EvalM (List Pending)) (load : List Pending → EvalM (List Arg))
    (drop : EvalM Unit) (finish : List Pending → EvalM Value → List Arg → EvalM Unit) : EvalM Result := do
  let ps ← prepare
  let args ← load ps
  let [hasher] := args | stuck "a hash of no hasher"
  let v ← match ← hasher.read with
    | .struct s fs => if s != hasherName then givenHash call hasher s (.struct s fs) else
      match fs with
      | [(_, .int n)] => pure (.num (.ofInt (.int .uint64) (ofWord (Hasher.mk (wordOf n)).finish)))
      | _ => stuck "a hasher without a state"
    | _ => stuck "a hash of no hasher"
  drop
  finish ps (pure v) args
  pure (.value v)

/-- A call that `result` computes from the values of its arguments, which are
read before the values last used are released. -/
def computedResult (result : List Value → EvalM Value) (prepare : EvalM (List Pending))
    (load : List Pending → EvalM (List Arg)) (drop : EvalM Unit)
    (finish : List Pending → EvalM Value → List Arg → EvalM Unit) : EvalM Result := do
  let ps ← prepare
  let args ← load ps
  let v ← result (← args.mapM (·.read))
  drop
  finish ps (pure v) args
  pure (.value v)

/-- A call that `result` gives the value of from those of its arguments
(#1770), when it takes them (`computedResult`). -/
def readingResult (result : List Value → Option Value) :=
  computedResult fun args => match result args with
    | some v => pure v
    | none => stuck "a call on values that it does not take"

/-- The value of a call of the function `f` on numbers. The run ends there
when `f` is one that stops it (`stopCode?`, #1906). -/
def numberValue (f : Name) (args : List Value) : EvalM Value := do
  if let some code := stopCode? f args then fail (.exited code)
  if let some v := numberResult f args then return v
  let some op := indexCall? f | stuck "a call on values that it does not take"
  let building := (← get).system.isNone
  let phase : IndexPhase := if building then .building else .running
  let some v := indexValue phase op args | throw (.outside (noIndexResult op))
  pure v

/-- The step `step` of an operation on an atomic value, or a fence (#2069).
`enter` ends the turn of the thread before the operation, which it begins;
`kind` says whether it reads. `leave` ends the operation, and `kind` says
whether it wrote: not (0), without reading (1), or after it (2). What they hand
on between threads depends on the ordering of the number `order`
(`Core.orderings`). The place of the value is the last that `load` reads, which
gives these numbers. -/
def atomicStep (step : Name) (load : EvalM (List Int)) : EvalM Unit := do
  if step == "enter" then turn
  if (← get).threads.races.isNone then return
  withRaces fun s => (none, { s with begins := step != "fence" })
  let numbers ← load
  let order := numbers.headD 4
  let kind := numbers.getD 1 0
  let acquires := order == 1 || order ≥ 3
  let releases := order ≥ 2
  let some place := (← get).threads.races.bind (·.atomic)
    | withRaces fun s => (none, s.fence acquires releases)
  withRaces fun s => (none, { s with begins := false, atomic := none })
  if step == "enter" then
    if kind == 1 then noteAccess place .atomicRead
    withRaces fun s =>
      (none, { (if kind == 1 then s.acquire place acquires else s) with atomic := some place })
  else
    -- The ordering of a `compare_exchange` depends on what it found.
    if kind != 1 then withRaces fun s => (none, s.acquire place acquires)
    if kind > 0 then
      noteAccess place .atomicWrite
      withRaces fun s => (none, s.release place releases (kind == 2))

/-- Load the arguments before releasing the values last used by the
call. A range passed to `iter` is read by value. For `next` the place
itself advances. A loop uses its own private cursor. A String operation
takes the `fuel` left, and `call` runs what writes a struct. -/
def builtinResult (prog : Program) (fuel : Nat) (call : GetterCall) (env : Env) (f : Name) (args : List Expr)
    (reference : Expr → EvalM Ref) (read : Expr → EvalM Value) (prepare : List Param → List Expr → EvalM (List Pending))
    (load : List Pending → EvalM (List Arg)) (drop : EvalM Unit)
    (cleanup : List Pending → EvalM Value → List Arg → EvalM Unit) : EvalM Result := do
  if let (some op, some sig) := (Check.stringOp f, Check.stringSig f) then
    return ← stringResult fuel call op (prepare sig.params args) load drop cleanup
  if let (some (_, op, _), some sig) := (Check.numInPlaceOp f, Check.numInPlaceSig f) then
    return ← numInPlaceResult op (prepare sig.params args) load drop cleanup
  if let (some c, some sig) := (VectorCall.ofName? f, Check.vectorSig f) then
    return ← computedResult (vectorResult c sig.result) (prepare sig.params args) load drop cleanup
  if let some sig := Check.hashSig f then
    return ← if f == Check.hashFinish then hashFinishResult call (prepare sig.params args) load drop cleanup
      else if (Check.hashedTy? f).isSome then hashIntoResult prog call (Check.rawHash f) (prepare sig.params args) load drop cleanup
      else readingResult (hashResult f) (prepare sig.params args) load drop cleanup
  if let (some step, some sig) := (atomicStep? f, Check.numberSig f) then
    atomicStep step do
      (← load (← prepare sig.params args)).take 2 |>.mapM fun a => do asInt (← a.read)
    drop
    return .value .none
  if let some sig := Check.numberSig f then
    return ← computedResult (numberValue f) (prepare sig.params args) load drop cleanup
  if let some sig := Check.foreignSig f then
    return ← computedResult (foreignTextResult f) (prepare sig.params args) load drop cleanup
  if let some sig := Check.inputSig f then
    return ← computedResult (inputResult f) (prepare sig.params args) load drop cleanup
  if let some sig := Check.tableSig f then
    return ← readingResult (tableResult f) (prepare sig.params args) load drop cleanup
  if let (some g, some sig) := (Check.systemCall? f, Check.systemSig f) then
    let ps ← prepare sig.params args
    let args ← load ps
    let v ← systemStep g (← args.mapM (·.read))
    drop
    cleanup ps (pure v) args
    return .value v
  let release := drop *> cleanup [] (pure .none) []
  let finish (v : Value) : EvalM Result := do
    release
    pure (.value v)
  match f, args with
  | "$catch", ts => do
    let (_, t) ← currentError env
    pure (.value (.bool ((operandTypes ts).contains t)))
  | "$caught", _ => do pure (.value (← currentError env).1)
  | "$throw", [.transfer (.var x)] | "$throw", [.place (.var x)] => do
    let some b := env.lookup x | stuck s!"unknown variable {x}"
    let v ← take b.ref
    release
    throw (.raised v b.ty)
  | "Error", args | "$raise", args => do
    let msg ← errorMessage env read (f != "Error") args
    release
    if f == "$raise" then throw (raiseText msg)
    pure (.value (.error msg))
  | "$none", _ => finish .none
  | "$fromAddress", [a] => finish (.pointer (.address (addressWord (← asInt (← read a)))))
  | "len", [a] => finish (← lenOf (read a))
  | "iter", [a] => finish (← read a)
  | "next", [a] => finish (← advanceRange prog (← reference a))
  | "range", args => do
    let vs ← load (← prepare (Check.rangeParams args.length) args)
    release
    .value <$> rangeOf (RangeType.ofArity args.length .int).form (← vs.mapM rangeArg)
  | rangeMore, [.place (.var x)] | rangeNext, [.place (.var x)] =>
    finish (← rangeStep env x (f == rangeNext))
  | _, _ =>
    if (libraryFunction? f).any (·.1 == reprWriter) then throw (.outside "a representation of a type without a name")
    if f.startsWith (someBytes ++ ".") then throw (.outside "a number with bytes that are not defined")
    stuck s!"unknown function {f}"

/-- The descriptor of the output that a `print` writes to: the value of
`output` (`splitOutput`), or 1, the output of the program. -/
def outputNumber (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (output : Option Expr) : EvalM Nat := do
  let some e := output | return 1
  let v ← load (← operand e)
  return (v.whole?.map (·.toNat)).getD 1

/-- Writes the line of a `print` with the arguments `args` to the output that
they name, and gives what they gave. The values of a
`write` on an output (`TextLayout.directMark`) go there piece by piece. -/
def printLine (env : Env) (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (args : List Expr) (call : GetterCall) : EvalM (List Written) := do
  turn
  let (given, output) := splitOutput args
  let d ← outputNumber operand load output
  if writesDirectly args then
    return (← writtenParts env operand load given call (.output d)).2
  writtenLine env operand load given call d

/-- The same argument pack supplies a line of output, with spaces, or
a String value with no separators, or what `w.write(…)` gives the
writer `w` (`Check.writesText`, #1333). Reading precedes cleanup. -/
def writingResult (env : Env) (f : Name) (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (args : List Expr) (drop : EvalM Unit) (finish : List Pending → EvalM Value → List Arg → EvalM Unit)
    (call : GetterCall) : EvalM Result := do
  if Check.writesText f then
    let w :: rest := args | stuck "a write with no receiver"
    let .loc r ← operand w | stuck "a write to no location"
    let vs ← writtenArgs env operand load rest call
    let vs' : List Value := vs.map Written.value
    if f == Check.stringWriteOpen then openWriter r
    else if f == Check.stringWriteClose then closeWriter r
    else if f == Check.stringWriteRepr then vs'.forM fun v => putPieces call r v.reprPieces
    else if f == Check.stringWritePart then vs'.forM (writePart call r)
    else writeValues call r vs' (f == Check.stringWriteAll || f == Check.stringWrite && vs.length > 1)
    endWritten call args 1 vs drop finish .none
    return .value .none
  let (v, vs) ← if f == "String" then do
      let (written, vs) ← writtenParts env operand load args call (if writesOnce args then .buffer else .text)
      pure (Value.string (written "" ""), vs)
    else do pure (Value.none, ← printLine env operand load args call)
  endWritten call args (if (splitLayout args).1.isSome then 1 else 0) vs drop finish v
  pure (.value v)

/-- A `print` statement writes its arguments' line and keeps the variables. -/
def printStmt (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (env : Env) (args : List Expr) (call : GetterCall) : EvalM Env := do
  destroyWritten call (writtenTemps (← printLine env operand load args call))
  pure env

end MojoGrimoire.Interp
