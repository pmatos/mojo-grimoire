import MojoGrimoire.Interp.Range

/-!
The preparation of a call's arguments, in the order that
`MojoGrimoire.Interp.Args` describes, the temporary an element of an `Int`
passed `mut` or `ref` becomes included (#222).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- Locate an element, retaining its reference when it has one.
A nested access through a range getter, such as `r[i][0]`, uses
the computed integer directly. -/
def indexedRef (base : Result) (k : Int) : EvalM Result := do
  let v ← base.read (elements := false)
  match v with
  | .list es _ =>
    let .ref r := base | stuck "expected a sequence location"
    let j ← position es.length k
    pure (.ref { r with path := r.path ++ [.elem j] })
  | .int _ => do let _ ← position 1 k; pure base
  | .struct s fs =>
    let some t := rangeType? (.struct s) | stuck "expected a range"
    pure (.value (← rangeIndex t fs k))
  | _ => stuck "index into a value that is not a sequence"

/-- The value of the element of an `Int` read late, at `base`
(`Operand.intElem`): its index `i` is read with `load`, then `pre` dies,
the element is read, its index checked, and `early` then `post` die. -/
def loadElem (load : Operand → EvalM Value) (drop : List Place → EvalM Unit) (base : Result)
    (i : Operand) (pre early post : List Place) : EvalM Value := do
  let k ← asInt (← load i)
  drop pre
  let v ← (← indexedRef base k).read
  drop (early ++ post)
  pure v

/-- A reference already has a location. A computed result passed on
as a place needs storage of its own. -/
def Result.location : Result → EvalM Ref
  | .ref r => pure r
  | .value v => alloc v

/-- Resolve a place from its parent, running a root call once at this
operand. Locate the receiver before the index runs and read it after
the index. An index can change a range. -/
def placePart (prog : Program) (env : Env) (parent : Place → EvalM Result)
    (eval : Expr → EvalM Value) (call : Expr → EvalM Result) : Place → EvalM Result
  | .var x => do pure (.ref (← lookupVar env x))
  | .deref _ e => do
    let r ← call e
    pure (.ref (← r.location))
  | .field q f => do
    let .ref r ← parent q | stuck "field of a computed scalar"
    pure (.ref { r with path := r.path ++ [← fieldStep prog env q f] })
  | .index q i => do
    let base ← parent q
    let k ← asInt (← eval i)
    indexedRef base k
  | .transferred q => parent q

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
  let .list es cap ← readRef r (elements := false) | stuck s!"{m} on a value that is not a list"
  listMethodOn r es cap m vs

/-- The parameters `ps` of a call of `fd` with the arguments `args`, as
the call passes them: a `var` parameter that `fd`'s origin names and whose
argument is a transfer `p^` takes `p` in place, as a `ref` one, so that
the reference the call returns names `p`, whose value the callee consumes
(#888). -/
def inPlace (fd : FunDecl) (ps : List Param) (args : List Expr) : List Param :=
  match fd.origin with
  | none => ps
  | some os => (ps.zip args).map fun (prm, a) =>
    if prm.conv == .owned && os.contains prm.name && a matches .transfer _ then { prm with conv := .ref }
    else prm

/-- The parameters of a call of the function `fd` that take its arguments
`args`, its `out` parameters left out (`inPlace`). -/
def callParams (fd : FunDecl) (args : List Expr) : List Param :=
  inPlace fd (fd.params.filter (·.conv != .out)) args

/-- A method's receiver and the parameters that take the other
arguments. As at lookup, a leading result never takes an argument. -/
def methodParams (fd : FunDecl) (args : List Expr) : Option (Param × List Param) := do
  let sig := funSig fd true
  return (← sig.self, inPlace fd sig.params args)

/-- The receiver `p`, at `r`, of a call of the method `fd` whose `self` is
`self`, prepared by its convention: `q^` passed to a `var` or `deinit`
`self` is moved, or taken in place when `fd`'s origin names a `var` `self`
(`inPlace`); any other receiver is copied to those, and is borrowed
otherwise, but loaded when it is used by value. -/
def receiverPending (prog : Program) (fd : FunDecl) (self : Param) (p : Place) (r : Ref) : Pending :=
  match consumedReceiver self.conv p with
  | some q => if self.conv == .owned && (fd.origin.getD []).contains self.name then .arg (.place r) else .move q
  | none => if self.conv == .owned || self.conv == .deinit then .copy (.loc r)
    else if passedByValue prog self then .load (.loc r) else .arg (.place r)

/-- Prepare one call argument in evaluation order. A `var` argument that is
a transfer `p^` is moved once every argument has been read, and a `read`,
`ref` or `mut` one borrows `p`, as Mojo borrows a transfer that it does not
need to move. A scalar literal borrowed by the callee is copied when the
pending arguments are loaded. -/
@[inline] def prepareArg (prog : Program) (env : Env) (locate : Place → EvalM Ref)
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
    if lateOperand prog env a then return .copy (← operand a)
    return .copy (.ofResult (← copyResult a))
  | .deinit, a => do
    if a matches .place _ then return .copy (← operand a)
    if a matches .list .. then return .copy (← operand a)
    if lateOperand prog env a then return .copy (← operand a)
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
  | _, a => match lateTemp prog env a with
    | some (x, _) => do
      let o ← operand a
      if passedByValue prog prm then pure (.load o) else pure (.literal o (some x))
    | none =>
      if lateOperand prog env a then do
        let o ← operand a
        pure (if passedByValue prog prm then .load o else .temp o)
      else do match ← result a with
        | .ref r => if passedByValue prog prm then pure (.load (.loc r)) else pure (.arg (.place r))
        | .value v =>
          if passedByValue prog prm then pure (.arg (.value v))
          else do pure (.arg (.temp (← alloc v)))

/-- The argument that the pending argument `p` gives once it is read, given
how to read an operand, `load`, call the getter of a subscript read late,
`getter`, and locate a place, `locate`. -/
@[inline] def loadArgWith (env : Env) (load : Operand → EvalM Value) (getter : GetterCall)
    (locate : Place → EvalM Ref) : Pending → EvalM Arg
  | .arg a => pure a
  | .load o | .copy o => do pure (.value (← load o))
  | .temp (.getter fd as pre early post) => do
    match ← getter fd as pre early post with
    | .ref r => pure (.place r)
    | .value v => do pure (.temp (← alloc v.narrow))
  | .temp o | .literal o none => do pure (.temp (← alloc (← load o).narrow))
  | .literal o (some x) => do pure (.place (← fillTemp env x (← load o).narrow))
  | .move q => do pure (.value (← take (← locate q)))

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
into the same place even if the index changes later. An element marked as
read late, passed `ref`, is no place here: it is read into its immutable
temporary when the arguments are loaded (`loadArgWith`, #1582). -/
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
  | list _ _ | listInit _ _ | withDrops _ _ _ _ | temp _ _ | funRef _ | callValue _ _ _ =>
    cases arg with
    | arg a => cases a <;> rfl
    | load o | copy o | temp o | literal o n | move p => rfl

/-- The temporary step of an argument of a variable leaves it as it is. -/
theorem intElemArg_var (prog : Program) (env : Env) (prm : Param) (x : Name) (arg : Pending) :
    intElemArg prog env prm (.place (.var x)) arg = pure arg :=
  intElemArg_eq_pure prog env prm _ arg (fun _ h => by cases h; rfl)

end MojoGrimoire.Interp
