import MojoGrimoire.Interp.Range
import MojoGrimoire.Interp.Unwind
import MojoGrimoire.Check.FnTypes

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

/-- The base `base` of an element of an `Int` read late: the place it
locates, or the value of an element of an `Int` read late itself, read
with `load`. -/
def baseResult (load : Operand → EvalM Value) : Operand → EvalM Result
  | .loc r => pure (.ref r)
  | o => do pure (.value (← load o))

/-- The base of the element of an `Int` read late at the place `p`, with
`locate` and `operand`: the place located, or, when it is itself an element
of an `Int`, `q[j]`, an element read late too, whose index `j` is read with
it, as the index of a subscript read late is (#1582). -/
def intElemBase (prog : Program) (env : Env) (locate : Place → EvalM Result)
    (operand : Expr → EvalM Operand) : Place → EvalM Operand
  | p@(.index q j) =>
    if placeTy prog env q == some .int then do
      pure (.intElem (← intElemBase prog env locate operand q) (← operand j) [] [] [])
    else do pure (.ofResult (← locate p))
  | p => do pure (.ofResult (← locate p))

/-- The value of the element of an `Int` read late, at `base`
(`Operand.intElem`): its base is read (`baseResult`), its index `i` with
`load`, then `pre` dies, the element is read, its index checked, and
`early` then `post` die. -/
def loadElem (load : Operand → EvalM Value) (drop : List Place → EvalM Unit) (base : Operand)
    (i : Operand) (pre early post : List Place) : EvalM Value := do
  let b ← baseResult load base
  let k ← asInt (← load i)
  drop pre
  let v ← (← indexedRef b k).read
  drop (early ++ post)
  pure v

/-- Stores `w` with `store` into the element `k` of `base`, the base of an
element of an `Int` read late: into the place it locates, or, when it is
itself an element of an `Int` read late, `q[j]`, into the temporary that
element is read into, which reads `j`, and which is stored back into `q`
once `j` is read again, as a temporary passed `mut` is (`loadMutLate`,
#1582). `mid` runs once the base is read, before the store. -/
def storeElem (load : Operand → EvalM Value) (store : Value → Ref → EvalM Unit) (mid : EvalM Unit) :
    Operand → Int → Value → EvalM Unit
  | .intElem b j _ _ _, k, w => do
    let _ ← loadElem load (fun _ => pure ()) b.undropped j.undropped [] [] []
    let _ ← position 1 k
    mid
    storeElem load store (pure ()) b (← asInt (← load j)) w
  | o, k, w => do
    let .ref r ← indexedRef (← baseResult load o) k | stuck "a store into a computed element"
    mid
    store w r

/-- Stores the value `v` into `r`, then destroys with `destroy` the value
that `r` held, if any. -/
def storeInto (destroy : Value → EvalM Unit) (v : Value) (r : Ref) : EvalM Unit := do
  let old ← inspectRef r
  writeRef r v.narrow
  unless old.empty do destroy old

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

mutual
/-- Whether the index `e` of a getter is a place with no temporary in it, or
the call of a late getter that returns a reference and takes only such
indices (`refGetter`): what a setter that takes it `mut` changes there
changes that place (`byRefIndices`, #1582). -/
def plainIndex (prog : Program) : Expr → Bool
  | .place (.var _) | .place (.field (.var _) _) => true
  | .place (.index (.var _) (.int _)) | .place (.index (.var _) (.place (.var _))) => true
  | .withDrops e@(.call _ _) _ _ _ => plainIndex prog e
  | e@(.call _ (r :: args)) => refGetter prog e && plainIndex prog r && plainIndices prog args
  | _ => false

/-- Whether every index of `es` is a `plainIndex`. -/
def plainIndices (prog : Program) : List Expr → Bool
  | [] => true
  | e :: es => plainIndex prog e && plainIndices prog es
end

/-- The pending index `a` of a getter, prepared as the getter takes it, as
a reference: a place, or a reference that a getter returns, read by value
for the getter. -/
def byRef : Pending → Pending
  | .load (.loc r) => .arg (.place r)
  | .load o@(.getter ..) => .temp o
  | a => a

/-- The pending indices `as` of a getter, written `es`, each one that the
setter takes `mut`, for `prms`, and that is a `plainIndex`, passed as a
reference (`byRef`). -/
def refIndices (prog : Program) : List Param → List Expr → List Pending → List Pending
  | p :: ps, e :: es, a :: as =>
    (if p.conv == .mutable && plainIndex prog e then byRef a else a) :: refIndices prog ps es as
  | _, _, as => as

/-- The getter `o` of a subscript read late passed `mut`, written with the
receiver and indices `es`, whose setter `set` stores it back: an index
that the setter takes `mut` is passed to the getter, and so to the
setter, as a reference into the place it names, so that what the setter
changes there changes the place, as Mojo does (#1582). An index that
makes a temporary is passed by value, and what the setter changes there is
seen nowhere else. -/
def byRefIndices (prog : Program) : Option FunDecl → List Expr → Operand → Operand
  | some set, _ :: es, .getter fd (r :: as) pre early post =>
    .getter fd (r :: refIndices prog set.params.tail es as) pre early post
  | _, _, o => o

/-- Prepare one call argument in evaluation order. A `var` argument that is
a transfer `p^` is moved once every argument has been read, and a `read`,
`ref` or `mut` one borrows `p`, as Mojo borrows a transfer that it does not
need to move. A variable moved out at its last use is such a transfer
(`Expr.asTransfer`, #1594). A scalar literal borrowed by the callee is copied when the
pending arguments are loaded. A subscript read late passed `mut`, an
element of an `Int` among them, whose base is read late too when it is an
element of an `Int` (`intElemBase`), is read into a temporary that it
stores back (`Pending.mutLate`, #1582). -/
@[inline] def prepareArg (prog : Program) (env : Env) (locate : Place → EvalM Ref)
    (operand : Expr → EvalM Operand) (result copyResult : Expr → EvalM Result)
    (prm : Param) (a : Expr) : EvalM Pending :=
  let elemBase := intElemBase prog env (fun p => do pure (.ref (← locate p))) operand
  match prm.conv, a.asTransfer with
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
  | c, .place p =>
    if let (.mutable, some (q, i)) := (c, intElem prog env p) then do
      pure (.mutLate (.intElem (← elemBase q) (← operand i) [] [] []) none)
    else if passedByValue prog prm then do pure (.load (← operand (.place p)))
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
  | c, a => if let (.mutable, some (f, es, _)) := (c, lateCall prog a) then do
      let set := lateSetter prog f
      pure (.mutLate (byRefIndices prog set es (← operand a)) set)
    else if let (.mutable, some (q, i, pre, early, post)) := (c, lateElem prog env a) then do
      pure (.mutLate (.intElem (← elemBase q) (← operand i) pre early post) none)
    else match lateTemp prog env a with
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

/-- The argument that the subscript read late `o` passed `mut` gives once
it is read (`Pending.mutLate`, #1582): its index is read, then the element,
into a temporary that is stored back once the call is done, the last
argument first, after the index is read again: into the base of an element
of an `Int` (`storeElem`), with `drop` destroying what the index last uses
once the base is read and what the element does once it is stored, or
with the setter `set`, which `getter` calls with the receiver and the index
of the getter, read again, and the temporary, which the setter's call
destroys, or moves into a `var` value. The first read neither drops nor
destroys anything (`Operand.undropped`). With no setter, the getter's
reference is passed. -/
def loadMutLate (load : Operand → EvalM Value) (getter : GetterCall)
    (drop : List Place → EvalM Unit) : Operand → Option FunDecl → EvalM Arg
  | .intElem base i pre early post, _ => do
    let r ← alloc (← loadElem load drop base.undropped i.undropped [] [] []).narrow
    pure (.tempWith r (do
      storeElem load (fun v r => writeRef r v) (drop pre) base (← asInt (← load i)) (← readRef r)
      drop (early ++ post)) (base.temps ++ i.temps))
  | .getter fd args pre early post, none => do
    match ← getter fd args pre early post with
    | .ref r => pure (.place r)
    | .value v => do pure (.temp (← alloc v.narrow))
  | .getter fd args pre early post, some set => do
    let v ← getter fd (Pending.undroppedAll args) [] [] []
    let self := match args with
      | .load (.loc r) :: rest => .arg (.place r) :: rest
      | args => args
    let r ← alloc (← v.read).narrow
    pure (.tempWith r (do
      let value ← if set.params.getLast?.any (·.conv == .owned) then do pure (Arg.value (← take r))
        else pure (.temp r)
      discard (getter set (self ++ [.arg value]) pre early post)) (Pending.tempsAll args))
  | o, _ => do pure (.temp (← alloc (← load o).narrow))

/-- The argument that the pending argument `p` gives once it is read, given
how to read an operand, `load`, call the getter of a subscript read late,
`getter`, destroy places, `drop`, and locate a place, `locate`; a subscript
read late passed `mut` is read as `loadMutLate` says. -/
@[inline] def loadArgWith (env : Env) (load : Operand → EvalM Value) (getter : GetterCall)
    (drop : List Place → EvalM Unit) (locate : Place → EvalM Ref) : Pending → EvalM Arg
  | .mutLate o set => loadMutLate load getter drop o set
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

/-- The temporary that the element of an `Int` passed `ref` is passed as
(#222). A place through the element of an `Int`, `p[i]`, prepared as the
location of its base, holds no memory location: its value is copied into
an immutable temporary. An element marked as read late, passed `ref`, is
no place here: it is read into its immutable temporary when the arguments
are loaded (`loadArgWith`, #1582), and one passed `mut` is a temporary that
is stored back (`Pending.mutLate`). -/
def intElemArg (prog : Program) (env : Env) (prm : Param) (a : Expr) (arg : Pending) : EvalM Pending :=
  match arg, a with
  | .arg (.place r), .place p =>
    if intElemAt prog env p && prm.conv == .ref then do pure (.arg (.temp (← alloc (← readRef r).narrow)))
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
      | value v | temp r | tempWith r b m => rfl
    | load o | copy o | temp o | literal o n | move p | mutLate o s => rfl
  | int _ | bool _ | str _ | transfer _ | copy _ | call _ _ | method _ _ _ | unary _ _ | binary _ _ _
  | list _ _ | listInit _ _ | withDrops _ _ _ _ | temp _ _ | funRef _ | callValue _ _ _ =>
    cases arg with
    | arg a => cases a <;> rfl
    | load o | copy o | temp o | literal o n | move p | mutLate o s => rfl

/-- The temporary step of an argument of a variable leaves it as it is. -/
theorem intElemArg_var (prog : Program) (env : Env) (prm : Param) (x : Name) (arg : Pending) :
    intElemArg prog env prm (.place (.var x)) arg = pure arg :=
  intElemArg_eq_pure prog env prm _ arg (fun _ h => by cases h; rfl)

/-- The argument `a` of `callee` for `prm`, `rest` after it, prepared
(`prepareArg`, `intElemArg`) with `eval`, `operand`, `result`,
`copyResult` and `locate`, where the setter of `s[I] = V` builds the value
assigned as it evaluates it (`assignedOperand`). A literal or a late
getter that the callee takes `ref` as an index and calls in its turn
(`ArgTurn.called`) is read then (`load`), so that its getters run before
the arguments after it are evaluated; one that returns a reference gives
that reference. If its preparation raises,
what the arguments before it made, `made`, the last one first, dies
(`dropPendingArg`) before the error goes on; with no argument before it,
nothing needs to die. Only a setter, or an argument passed `ref`, is
taken in its turn (`takenInTurn`), so no other looks its callee up. -/
def prepareCallArg (prog : Program) (env : Env) (callee : Name) (rest : List Expr)
    (locate : Place → EvalM Ref) (eval : Expr → EvalM Value) (operand : Expr → EvalM Operand)
    (result copyResult : Expr → EvalM Result) (load : Pending → EvalM Arg)
    (made : List Pending) (destroy : Value → EvalM Unit) (prm : Param) (a : Expr) :
    EvalM Pending :=
  let setter := setterCallee callee
  let prepare : EvalM Pending := do
    let arg ← prepareArg prog env locate (assignedOperand setter rest eval operand)
      result copyResult prm a >>= intElemArg prog env prm a
    if (setter || prm.conv == .ref) && (argTurn prog callee (some prm) a).called then
      pure (.arg (← load arg))
    else pure arg
  if made.isEmpty then prepare else releasing (made.forM (dropPendingArg destroy)) prepare

/-- Whether a call whose parameters `prms` take the arguments `args` writes
back: whether an argument that it passes `mut` is a subscript read late
with a setter or an element of an `Int`, whose temporary is stored back
once it is done (`writeBacks`, #1582). -/
def backsIn (prog : Program) (env : Env) (prms : List Param) (args : List Expr) : Bool :=
  (prms.zip args).any fun (prm, a) => prm.conv == .mutable &&
    match lateCall prog a, a with
    | some (g, _), _ => (lateSetter prog g).isSome
    | none, .place p => intElemAt prog env p
    | none, a => (lateElem prog env a).isSome

/-- Whether the call `e` writes back (`backsIn`): a call of a function, a
construction, a method call or a call of a function value. -/
def writesBack (prog : Program) (env : Env) : Expr → Bool
  | .call f args => match findStruct prog f with
    | some sd => sd.init.any fun fd => backsIn prog env fd.params.tail args
    | none => (findCallee prog f).any fun fd => backsIn prog env (callParams fd args) args
  | .method p m args =>
    match placeTy prog env p with
    | some (.struct s) => ((findStruct prog s).bind (findMethod · m)).any fun fd =>
      (methodParams fd args).any fun (_, ps) => backsIn prog env ps args
    | _ => false
  | .callValue (.fn tps _ _) _ args => backsIn prog env (fnParamList tps) args
  | _ => false

end MojoGrimoire.Interp
