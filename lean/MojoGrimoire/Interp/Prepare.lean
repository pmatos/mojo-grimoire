import MojoGrimoire.Interp.Args

/-!
The preparation of a call's arguments, in the order that
`MojoGrimoire.Interp.Args` describes, the temporary an element of an `Int`
passed `mut` or `ref` becomes included (#222).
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
  | .deinit, .transfer p => pure (.move p)
  | .owned, a@(.withDrops (.list _ _) _ _ _) => do pure (.copy (← operand a))
  | .deinit, a@(.withDrops (.list _ _) _ _ _) => do pure (.copy (← operand a))
  | .owned, a => do
    if a matches .place _ then return .copy (← operand a)
    if a matches .list .. then return .copy (← operand a)
    if (lateCall prog a).isSome then return .copy (← operand a)
    return .copy (.ofResult (← copyResult a))
  | .deinit, a => do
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
  | _, a => match lateTemp prog a with
    | some (x, _) => do
      let o ← operand a
      if passedByValue prog prm then pure (.load o) else pure (.literal o (some x))
    | none => match lateCall prog a with
      | some _ => do
        let o ← operand a
        pure (if passedByValue prog prm then .load o else .temp o)
      | none => do match ← result a with
        | .ref r => if passedByValue prog prm then pure (.load (.loc r)) else pure (.arg (.place r))
        | .value v =>
          if passedByValue prog prm then pure (.arg (.value v))
          else do pure (.arg (.temp (← alloc v)))

/-- Whether the place is the element of an `Int`, `k[i]`, from the types of
the variables `env`: its base is an `Int`. -/
def intElemAt (prog : Program) (env : Env) : Place → Bool
  | .index q _ => placeTy prog env q == some .int
  | _ => false

/-- The temporary that the element of an `Int` is passed as (#222). A
place through the element of an `Int`, `p[i]`, prepared as the location of
its base, holds no memory location: passed `mut` its value is copied into a
temporary written back into that base once the call returns, and passed
`ref` into an immutable temporary. The base location was located, and its
index evaluated, when the argument was prepared, so the write-back stores
into the same place even if the index changes later. -/
def intElemArg (prog : Program) (env : Env) (prm : Param) (a : Expr) (arg : Pending) : EvalM Pending :=
  match arg, a with
  | .arg (.place r), .place p =>
    if intElemAt prog env p && (prm.conv == .mutable || prm.conv == .ref) then do
      let v ← readRef r
      if prm.conv == .mutable then pure (.arg (.tempBack r (← alloc v.narrow)))
      else pure (.arg (.temp (← alloc v.narrow)))
    else pure (.arg (.place r))
  | _, _ => pure arg

/-- Where the place is no element of an `Int`, the temporary step leaves an
argument as it is. -/
theorem intElemArg_eq_pure (prog : Program) (env : Env) (prm : Param) (a : Expr) (arg : Pending)
    (noIndex : ∀ q, a = .place q → intElemAt prog env q = false) :
    intElemArg prog env prm a arg = pure arg := by
  cases a with
  | place q =>
    cases arg with
    | arg a =>
      cases a with
      | place r => simp only [intElemArg]; rw [noIndex q rfl]; simp
      | value v | temp r | tempBack b r => rfl
    | load o | copy o | temp o | literal o n | move p => rfl
  | int _ | bool _ | str _ | transfer _ | copy _ | call _ _ | method _ _ _ | unary _ _ | binary _ _ _
  | list _ _ | listInit _ _ | withDrops _ _ _ _ | temp _ _ =>
    cases arg with
    | arg a => cases a <;> rfl
    | load o | copy o | temp o | literal o n | move p => rfl

/-- The temporary step of an argument of a variable leaves it as it is. -/
theorem intElemArg_var (prog : Program) (env : Env) (prm : Param) (x : Name) (arg : Pending) :
    intElemArg prog env prm (.place (.var x)) arg = pure arg :=
  intElemArg_eq_pure prog env prm _ arg (fun _ h => by cases h; rfl)
