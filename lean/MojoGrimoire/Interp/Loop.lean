import MojoGrimoire.Core.Way
import MojoGrimoire.Interp.Range

/-!
The steps of a loop: its test, an iteration of its body, and how a
`break` or a `continue` leaves the body (#276). The innermost loop
catches the signal that either statement throws (`Signal.exited`), so a
`break` ends the loop and a `continue` goes on to its next test. What an
error or a `return` destroys as it leaves a scope is here too (`unwindStep`).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- Test the private range copy `x` for another element, or take it if
`advance`. Only its current position changes. A field write may have
made a descending stride zero, in which case every step gives the same
element. No step depends on the number of iterations still affordable. -/
def rangeStep (env : Env) (x : Name) (advance : Bool) : EvalM Value := do
  let slot ← lookupVar env x
  let (t, state) ← readCursor slot
  match state with
  | .integers (.repeating value) =>
    pure (if advance then integerValue t.kind value else .bool true)
  | .integers (.finite r) =>
    unless advance do return .bool r.hasNext
    let some (next, _) := r.advance? t.kind .loop | fail .indexOutOfBounds
    writePosition slot t next
    pure (integerValue t.kind r.start)
  | .floats r i =>
    unless advance do return .bool (← floatRangeHasNext r i)
    writeIdx slot (i + 1)
    pure (.num (.float (r.element i)))

/-- Runs `act`, an iteration of a loop's body, and says whether the loop
goes on to its next test: it does when the body ends or a `continue`
leaves it, and not when a `break` does. A `break` or a `continue` gives
back the levels that the steps it leaves took (`nested`). -/
def iterate {α : Type} (act : EvalM α) : EvalM Bool := do
  let d := (← get).depth
  tryCatch (do let _ ← act; pure true) fun
    | .exited k => do modify ({ · with depth := d }); pure (k == .continueLoop)
    | e => throw e

/-- One test of a loop in the scope `env`: when `test` gives `True`, runs
`body`, an iteration, and then `next`, the loop's next test, unless a
`break` left the body; otherwise the loop ends in `env`. It is compiled into
the loop itself, so that the next test takes the place of this one on the
native stack, and a loop of any length runs. -/
@[inline] def loopTest (env : Env) (test : EvalM Value) (body next : EvalM Env) : EvalM Env := fun m =>
  let round : EvalM Bool := do if ← asBool (← test) then iterate body else pure false
  match round m with
  | .done again m => if again then next m else .done env m
  | .stopped e m => .stopped e m
  | .paused m rest => (Part.paused m rest).bind fun again => if again then next else pure env

/-- One test of a loop, as the steps that it does in turn. -/
theorem loopTest_eq (env : Env) (test : EvalM Value) (body next : EvalM Env) :
    loopTest env test body next = (do
      if ← asBool (← test) then
        if ← iterate body then next else pure env
      else pure env) := by
  have round : loopTest env test body next = (do
      let again ← (do if ← asBool (← test) then iterate body else pure false)
      if again then next else pure env) := by
    funext m
    simp only [loopTest, bind, Pausing.bind]
    split <;> simp_all <;> split <;> rfl
  rw [round]
  simp only [bind_assoc]
  congr 1; funext v; congr 1; funext go
  cases go <;> simp

/-- Enter a protected scope. The sentinel separates the locals a
transfer leaves behind from the bindings the next clause can still see.
Its reference is never read. -/
def protectedEnv (env : Env) : Env :=
  ("$scope", ⟨⟨0, []⟩, false, .noneType, false, none⟩) :: env

/-- The mark between a body's parameters and its locals. Its reference is
never read. -/
def frameMark : Name × Binding := ("$frame", ⟨⟨0, []⟩, false, .noneType, false, none⟩)

/-- Destroys the fields that the struct at `r` still holds, in order, and
not the struct. -/
def dropFields (r : Ref) (destroy : Value → EvalM Unit) : EvalM Unit := do
  match ← inspectRef r with
  | v@(.struct _ fs) =>
    writeRef r v.blank
    fs.forM fun (_, w) => unless w.empty do destroy w
  | _ => pure ()

/-- Conditional cleanup of the value at `r`: nothing when it holds nothing,
and the fields it holds, in order, when it is a struct partly built, as an
error out of its initializer leaves it (#1593). -/
def dropPresent (r : Ref) (destroy : Value → EvalM Unit) : EvalM Unit := do
  match ← inspectRef r with
  | v@(.struct ..) =>
    if v.empty || v.initialized then destroyRef r destroy true else dropFields r destroy
  | _ => destroyRef r destroy true

/-- Whether the fields of the variable `x`, bound by `b`, die one by one:
those of the `self` that an initializer builds and of a `deinit` parameter,
which have no `__deinit__` to run. -/
def fieldByField (x : Name) (b : Binding) : Bool :=
  b.conv == some .deinit || b.conv == some .out && x == "self"

/-- Whether the place `p`, which dies as a call ends, dies there too when
the callee raises. A variable does. A part of a variable does not while the
variable is whole: it dies there only because the statements after the call
assign it again, which an error never reaches, and the variable then dies as
one value where its own turn comes, or stays the caller's (#1592). -/
def diesRaised (env : Env) (p : Place) : EvalM Bool := do
  let (x, path) := splitPlace p
  if path.isEmpty then return true
  let some b := env.lookup x | return true
  pure (fieldByField x b || !(← inspectRef b.ref).initialized)

/-- Destroys what the parameter `x`, bound by `b`, still holds when an error
leaves the function, but for one the function owns, or one of its caller's. -/
def leaveRaised (destroy : Value → EvalM Unit) : Name × Binding → EvalM Unit
  | (x, b) =>
    if fieldByField x b then dropFields b.ref destroy
    else if b.conv == some .out then dropPresent b.ref destroy
    else pure ()

/-- The bindings of `env` up to the nearest protected boundary, in the
order in which an error destroys them, for a `release` that goes through
its list from the end: the locals, newest first by where they are
declared, and the parameters, newest first, which die first (#1593). The
pending result of a `return` dies before all of them (#1460), and so does
the value that an `out` parameter names (#1592). -/
def unwindOrder (env : Env) : Env × Env :=
  let (results, scope) := (env.takeWhile (·.1 != "$scope")).partition fun (x, b) =>
    x == resultName || b.conv == some .out
  let locals := scope.takeWhile (·.1 != frameMark.1)
  (locals.reverse, scope.drop (locals.length + 1) ++ results)

/-- The operation of `e`, without the places that die around it. -/
def innermost : Expr → Expr
  | .withDrops e .. => innermost e
  | e => e

/-- The call at the top of the statement `s`, if one is. -/
def topCall : Stmt → Option Expr
  | .expr e | .discard e | .decl _ _ (some e) | .assign _ e => some (innermost e)
  | _ => none

/-- The places that the statements at the start of `rest` destroy. -/
def leadingDrops : List Stmt → List Place
  | .drop p :: rest => p :: leadingDrops rest
  | _ => []

/-- An exception skips the remaining statements, including any scheduled
destruction. A return must leave the outer bindings live until cleanup
has run. Unwind the bindings through the nearest protected boundary,
in the order of `unwindOrder`, the temporaries that the statement left
(`defer`) right after the parameters. A destructor that runs on the way finds none of them. When the callee of the call at the top of
`s` raised, the values that die right after `s`, at the start of `rest`,
die first, with `drop`, as the call's normal end would destroy them
(#1593), but for the value that `s` never stored (`filled`). -/
def unwindStep (env : Env) (release : Env → EvalM Unit) (destroy : Value → EvalM Unit)
    (drop : List Place → EvalM Unit)
    (s : Stmt) (rest : List Stmt) (step : EvalM Env) : EvalM Env := do
  let d := (← get).depth
  tryCatch step fun
    | sig@(.raised ..) | sig@(.returned _) => do
      modify ({ · with depth := d })
      let top := (← get).raisedAt
      let later := (← get).deferred
      modify ({ · with raisedAt := none, deferred := [] })
      if sig matches .raised .. && top.isSome && top == topCall s then
        drop (← ((leadingDrops rest).filter (some · != filled s)).filterM (diesRaised env))
      let (locals, params) := unwindOrder env
      params.reverse.forM fun b => do
        release [b]
        if sig matches .raised .. then leaveRaised destroy b
      later.forM destroy
      release locals
      throw sig
    | sig => throw sig

/-- `return value` leaves the body with the reference `ref` names when
`refs` holds, else with the result `ret` gives, or with none. -/
def returnStmt (refs : Bool) (ref : Expr → EvalM Ref) (ret : Expr → EvalM Result)
    (value : Option Expr) : EvalM Env := do
  let r ← match value with
    | none => pure (Result.value .none)
    | some e => if refs then do pure (Result.ref (← ref e)) else ret e
  throw (.returned r)

/-- The way out of a body that the signal `s` takes, if a cleanup runs on it. -/
def Signal.way? : Signal → Option Way
  | .raised .. => some .raised
  | .returned _ => some .returned
  | .exited k => some (.exit k)
  | _ => none

/-- Runs `cleanup` while the result `r` of a `return` waits: a value is an
owned variable of the cleanup's scope, which the cleanup may destroy, and
is what the `return` gives in the end (#1460). -/
def holdingResult (env : Env) (r : Result) (cleanup : Env → EvalM Env) : EvalM Result := do
  match r with
  | .ref _ => do discard (cleanup env); pure r
  | .value v =>
    let cell ← alloc v
    discard (cleanup ((resultName, ⟨cell, true, .noneType, false, none⟩) :: env))
    pure (.value (← inspectRef cell))

/-- How `body` ends: at its normal end, or with a signal, the depth of the
entry restored. Machine failures and operations outside the subset end
execution. -/
def completion (body : EvalM Env) : EvalM (Option Signal) := do
  let d := (← get).depth
  tryCatch (do discard body; pure none) fun
    | s@(.error _) | s@(.outside _) => throw s
    | s => do modify ({ · with depth := d }); pure (some s)

/-- Run cleanup once after a body that ended as `pending` says: the copy that
`cleanup` holds for the way that it took (`wayCopy`). A
signal from cleanup supersedes the pending one. -/
def runCleanup (env : Env) (pending : Option Signal) (run : Env → List Stmt → EvalM Env)
    (cleanup : List Stmt) : EvalM Unit := do
  let copy := wayCopy (pending.bind Signal.way?) cleanup
  match pending with
  | some (.returned r) => throw (.returned (← holdingResult env r (run · copy)))
  | some s => do discard (run env copy); throw s
  | none => discard (run env copy)

/-- Only exceptions from the protected body go to the handler. Neither
a handler nor what follows the body on another way catches its own errors:
`rest`, which takes how the body ended, runs an `else` suite, or the cleanup
of a body that a `with` protects (`$leaving`, #1821). Resume at the
entry depth, preserving stores and output. -/
def runHandler (env : Env) (body : EvalM Env) (handler : Env → EvalM Env)
    (rest : Option Signal → EvalM Unit) : EvalM Unit := do
  match ← completion body with
  | some (.raised v t) =>
    let r ← alloc v
    discard (handler (("$exception", ⟨r, false, t, false, none⟩) :: env))
  | pending => rest pending

/-- Runs `body`, a case of a `match`, and `rest`, the cases after it, only
when the case fails (`LoopExit.nextCase`, #1810). -/
def runCases (body rest : EvalM Env) : EvalM Unit := do
  let d := (← get).depth
  let failed ← tryCatch (do discard body; pure false) fun
    | .exited .nextCase => do modify ({ · with depth := d }); pure true
    | s => throw s
  if failed then discard rest

/-- A guarded statement has two scoped blocks just like a conditional.
The private head identifies how control passes between them. -/
def runBranches (env : Env) (test : Expr → EvalM Value)
    (run : Env → List Stmt → EvalM Env) (c : Expr) (a b : List Stmt) : EvalM Env := do
  match c with
  | .call "$finally" [] => do runCleanup env (← completion (run (protectedEnv env) a)) run b
  | .call "$try" [] =>
    let completed (success : List Stmt) : Option Signal → EvalM Unit
      | some s => throw s
      | none => discard (run env success)
    let (body, rest) := match a with
      | [.ifElse (.call "$success" []) body success] => (body, completed success)
      | [.ifElse (.call "$leaving" []) body cleanup] => (body, fun pending => runCleanup env pending run cleanup)
      | _ => (a, completed [])
    runHandler env (run (protectedEnv env) body) (fun inner => run inner b) rest
  | .call "$cases" [] => runCases (nested 1 (run env a)) (nested 1 (run env b))
  | _ =>
    let blk := if ← asBool (← test c) then a else b
    discard (nested 1 (run env blk))
  pure env

end MojoGrimoire.Interp
