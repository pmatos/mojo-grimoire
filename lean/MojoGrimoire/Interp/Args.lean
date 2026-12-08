import MojoGrimoire.Interp.Machine
import MojoGrimoire.Check.State

/-!
The arguments and operands of the evaluator (`MojoGrimoire.Interp.Eval`):
what a call receives, what evaluation finds of an operand before it
reads it, once every operand of its operation is evaluated, the
binding of a function's parameters to its arguments, the indices of
an assigned place, evaluated before its value, the line that `print`
writes, what `_ = e` evaluates, the order in which the values that a call
made die (#199), and `and` and `or`.

An operand that is a place passed by value, or a call that returns a
reference, is only located when it is evaluated: as in Mojo, it is read
once every operand has been evaluated, so a call among the later operands
may change it first. A subscript `p[i]` of a struct that declares
`__getitem__` and `__setitem__`, which inference makes a call of the
getter (#191), is an operand of its own kind: Mojo locates its receiver
and evaluates its index in order, but calls the getter only when it
reads the operand (`MojoGrimoire.Check.lateGetter`), before it reads the
operation's other operands, but after it copies the arguments of `var`
parameters (`loadFirst`). The operand of a unary operator, and those of
`and` and `or`, are read at once. A value used by value (`byValueIn`), such
as an `Int`, a `Bool` or a `TrivialRegisterPassable` struct, passed to a
`read` parameter is passed by value: Mojo copies it.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- An argument as a call receives it: a place, passed by reference, or a
value, passed by moving or copying it. `temp` is a value passed to a
borrowing parameter in its own slot, which the caller destroys after the call. -/
inductive Arg where
  | place (r : Ref)
  | value (v : Value)
  | temp (r : Ref)

mutual
/-- An operand as evaluation first finds it: a place passed by value, or
the reference that a call returns, located but not yet read; the value of
any other expression; or a subscript of a struct, `getter fd args pre
early post`, whose getter `fd` is called with the arguments `args` when
the operand is read, destroying the values in `pre` once they are read,
and those in `early` then `post` once it is done, before and after the
temporaries it borrows (`Core.Expr.withDrops`). -/
inductive Operand where
  | loc (r : Ref)
  | val (v : Value)
  | getter (fd : FunDecl) (args : List Pending) (pre early post : List Place)

/-- An argument before the operands passed by value are read: `load o` is
read into a value when the call is made, `copy o` too, for a `var`
parameter, and `temp o` into a temporary passed to a borrowing
parameter. For a borrowed scalar literal, `literal o name` copies the
loaded operand into its named slot or a call-owned temporary. -/
inductive Pending where
  | arg (a : Arg)
  | load (o : Operand)
  | copy (o : Operand)
  | temp (o : Operand)
  | literal (o : Operand) (name : Option Name)
end

/-- The operand retained from evaluating an expression. A returned
reference is located now and may be read later. -/
def Operand.ofResult : Result → Operand
  | .ref r => .loc r
  | .value v => .val v

/-- When the operand `o` is read among its operation's: a subscript read
late, `1`, before any other, `2`. -/
def Operand.rank : Operand → Nat
  | .getter .. => 1
  | _ => 2

/-- When the pending argument `p` is read among its call's: a copy into a
`var` parameter first, `0`, then a subscript read late, then any other. -/
def Pending.rank : Pending → Nat
  | .copy o => if o.rank == 1 then 1 else 0
  | .load o | .temp o | .literal o _ => o.rank
  | .arg _ => 2

/-- When the operand `o` of the field of type `t` of a `@fieldwise_init`
construction is read: like an argument, copied first into a struct field. -/
def fieldRank (o : Operand) (t : Ty) : Nat :=
  if o.rank == 1 then 1 else if t matches .struct _ then 0 else 2

/-- Reads `xs` with `load`, by `rank`, each rank in order: Mojo copies into
`var` parameters, calls the getters of the subscripts read late, and reads
the other operands, in that order (#191). -/
def loadFirst {α β : Type} (rank : α → Nat) (load : α → EvalM β) (xs : List α) :
    EvalM (List β) := do
  if xs.all (rank · == 2) then return ← xs.mapM load
  let mut out : Array (Option β) := xs.toArray.map fun _ => none
  for r in [0, 1, 2] do
    for (x, i) in xs.zipIdx do
      if rank x == r then out := out.set! i (some (← load x))
  pure (out.toList.filterMap id)

/-- A value that a call makes and destroys once it returns, after the
values that its `early` drops destroy: the temporary passed as its `i`th
argument, or a hidden variable that elaboration gives a temporary origin
argument made in its arguments (#80). -/
inductive Made where
  | arg (i : Nat)
  | hidden (p : Place)

/-- What a call makes, in the order it makes it, whose arguments from the
`k`th are the pending arguments `ps`, and in each of which `hid` fills the
hidden variables it gives: for each argument, those hidden variables, then
the temporary it is evaluated into; then the temporaries of the subscripts
read late among them, which are read once every argument is evaluated. -/
def madeBy (k : Nat) (hid : List (List Place)) (ps : List Pending) : List Made :=
  (List.range (max hid.length ps.length)).flatMap (fun j =>
    (hid[j]?.getD []).map .hidden ++ if ps[j]? matches some (.arg (.temp _)) then [.arg (j + k)] else []) ++
  (ps.zipIdx k).filterMap fun (p, i) => if p matches .temp _ | .literal _ none then some (.arg i) else none

/-- Destroys, the last made first, as the compiler does (#199), what a call
made (`made`): the temporaries among its arguments `args` with `destroy`,
and the hidden variables with `drop`. -/
def dropMade (destroy : Value → EvalM Unit) (drop : Place → EvalM Unit) (args : List Arg)
    (made : List Made) : EvalM Unit :=
  made.reverse.forM fun
    | .arg i => match args[i]? with
      | some (.temp r) => destroyRef r destroy
      | _ => pure ()
    | .hidden p => drop p

/-- Writes the line that `print` writes of its operands `args`, given
`operand`, which evaluates an operand, and `load`, which reads one: the
operands are evaluated in order and then read (`loadFirst`), and a string
literal is written as it is. -/
def printLine (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (args : List Expr) : EvalM Unit := do
  let os ← args.mapM fun
    | .str t => pure (Sum.inl t)
    | a => do pure (Sum.inr (← operand a))
  let late := fun | Sum.inr (o : Operand) => o.rank | .inl _ => 2
  let parts ← loadFirst late (fun
    | .inl t => pure t
    | .inr o => do pure (← load o).show) os
  emit (" ".intercalate parts)

/-- Runs `_ = e`, given `locate`, which locates a place, `result`, which
evaluates any other expression, and `destroy`: a place, and the reference
that a call returns, are only located, and a value is destroyed (#250). -/
def discardWith (locate : Place → EvalM Ref) (result : Expr → EvalM Result)
    (destroy : Value → EvalM Unit) : Expr → EvalM Unit
  | .place p => do let _ ← locate p
  | e => do if let .value v ← result e then destroy v

/-- Recognizes a method-shaped built-in copy from the receiver's type,
without locating or reading it. A struct's declared method keeps its call
semantics. -/
def explicitBuiltinCopy (prog : Program) (env : Env) : Expr → Expr
  | e@(.method p "copy" []) =>
    match placeTy prog env p with
    | none => e
    | some t =>
      let declared := match t with
        | .struct s => ((findStruct prog s).bind (findMethod · "copy")).isSome
        | _ => false
      if !declared && (methodSig prog t "copy" 0).isOk then .copy p else e
  | e => e

/-- The getter, its arguments and its drops, of the operand `e` when it is
a subscript read late (`MojoGrimoire.Check.lateGetter`). -/
def lateCall (prog : Program) :
    Expr → Option (Name × List Expr × List Place × List Place × List Place)
  | .call f args => if lateGetter prog f then some (f, args, [], [], []) else none
  | .withDrops (.call f args) pre early post =>
    if lateGetter prog f then some (f, args, pre, early, post) else none
  | _ => none

/-- Prepare one call argument in evaluation order. A scalar literal borrowed
by the callee is copied when the pending arguments are loaded. -/
@[inline] def prepareArg (prog : Program) (locate : Place → EvalM Ref)
    (operand : Expr → EvalM Operand) (result copyResult : Expr → EvalM Result)
    (prm : Param) (a : Expr) : EvalM Pending :=
  match prm.conv, a with
  | .owned, a => do
    if a matches .place _ then return .copy (← operand a)
    if (lateCall prog a).isSome then return .copy (← operand a)
    return .copy (.ofResult (← copyResult a))
  | _, .place p =>
    if passedByValue prog prm then do pure (.load (← operand (.place p)))
    else do pure (.arg (.place (← locate p)))
  | _, .list .int [e] => do
    let o ← operand e
    pure (if passedByValue prog prm then .load o else .literal o none)
  | _, .temp x (.list .int [e]) => do pure (.literal (← operand e) (some x))
  | _, a => match lateCall prog a with
    | some _ => do
      let o ← operand a
      pure (if passedByValue prog prm then .load o else .temp o)
    | none => do match ← result a with
      | .ref r => if passedByValue prog prm then pure (.load (.loc r)) else pure (.arg (.place r))
      | .value v =>
        if passedByValue prog prm then pure (.arg (.value v))
        else do pure (.arg (.temp (← alloc v)))

/-- The variables a function starts with: its parameters bound to the
arguments, each owned when it is passed `var`. The temporaries are given
locations of their own. The result of an `out` parameter is a value of its
own type that the function leaves in a fresh cell, which the call reads
once the body returns. -/
def bindParams (prog : Program) (fuel : Nat) : List Param → List Arg → EvalM Env
  | prm :: prms, args => do
    if prm.conv == .out && prm.name != "self" then
      let cell ← alloc (← blankOf prog fuel prm.ty)
      let rest ← bindParams prog fuel prms args
      pure ((prm.name, ⟨cell, false, prm.ty, false⟩) :: rest)
    else match args with
      | [] => pure []
      | a :: rest => do
        let bound ← bindParams prog fuel prms rest
        let b ← match a with
          | .place r => do
            unless prm.conv == .out do discard (readRef r (elements := false))
            pure ⟨r, false, prm.ty, false⟩
          | .value v => do pure ⟨← alloc v, prm.conv == .owned, prm.ty, false⟩
          | .temp r => pure ⟨r, false, prm.ty, false⟩
        pure ((prm.name, b) :: bound)
  | [], _ => pure []

/-- The value that a call's result gives: a returned reference is read. -/
def Result.read : Result → EvalM Value
  | .value v => pure v
  | .ref r => readRef r

/-- What a call gives that its caller owns: the value it returns, or
nothing for a reference. -/
def Result.owned : Result → Value
  | .value v => v
  | .ref _ => .none

/-- The value of an `Int` or `Bool` written by `print`, or of a literal. -/
def asInt : Value → EvalM Int
  | .int n => pure n
  | _ => stuck "expected an Int"

/-- The truth value of a condition. -/
def asBool : Value → EvalM Bool
  | .bool b => pure b
  | _ => stuck "expected a Bool"

/-- The result of `not` or `truth` (`op`) on what its operand gives, `r`:
a reference is read in place, and a temporary value is destroyed by
`destroy` once it is tested (#187). -/
def testedResult (op : UnOp) (r : Result) (destroy : Value → EvalM Unit) : EvalM Value :=
  match r with
  | .ref r => do unary op (← readRef r)
  | .value v => do
    let w ← unary op v
    destroy v
    pure w

/-- The `__bool__` and the operand of `e`, when `e` is a call of a `__bool__`
whose `self` is `var` that inference made to test a struct operand
(`MojoGrimoire.Core.boolTest`). As the left operand of `and` or `or`, the
compiler gives `self` a copy of the operand, which may be the result,
and destroys a temporary operand once it is copied (#191). -/
def copiedTest (prog : Program) (e : Expr) : Option (FunDecl × Expr) :=
  (boolTest e).bind fun (s, x) =>
    ((findStruct prog s).bind (findMethod · "__bool__")).bind fun fd =>
      if fd.params.head?.any (·.conv == .owned) then some (fd, x) else none

/-- Calls the method `m` of the list at `r` with the values `vs` of its
arguments: `append` adds its element at the end, and `pop` takes out the
last element, or the one at its index, and gives it. -/
def listMethodOn (r : Ref) (m : Name) (vs : List Value) : EvalM Result := do
  let .list es ← readRef r (elements := false) | stuck s!"{m} on a value that is not a list"
  match m, vs with
  | "append", [v] => do
    writeRef r (.list (es ++ [v]))
    pure (.value .none)
  | "pop", [] => do
    let some v := es.getLast? | fail .indexOutOfBounds
    let w ← readValue v
    writeRef r (.list es.dropLast)
    pure (.value w)
  | "pop", [k] => do
    let j ← position es.length (← asInt k)
    let some v := es[j]? | fail .indexOutOfBounds
    let w ← readValue v
    writeRef r (.list (es.eraseIdx j))
    pure (.value w)
  | _, _ => stuck s!"unknown list method {m}"

/-- The list that the standard library's `range`, which only `List[u](…)`
takes (#121), gives for the arguments `args`, its `Int`s read by value as
a call reads `read` arguments. The fuel left at the call, `fuel`, bounds
its length: a longer range runs out of fuel before the list is built. -/
def rangeOf (fuel : Nat) (args : List Arg) : EvalM Value := do
  let ks ← args.mapM fun
    | .value v => asInt v
    | .temp r => do asInt (← readRef r)
    | .place _ => stuck "range reads its Ints by value"
  let (a, b, c) ← match ks with
    | [b] => pure (0, b, 1)
    | [a, b] => pure (a, b, 1)
    | [a, b, c] => pure (a, b, c)
    | _ => stuck "range with no argument or more than three"
  rangeList fuel a b c

/-- The binding of the variable `x`. -/
def lookupVar (env : Env) (x : Name) : EvalM Ref := do
  let some b := env.lookup x | stuck s!"unknown variable {x}"
  pure b.ref

/-- Moves the value `v` of a temporary into its hidden variable `x`, which
its declaration left blank (`MojoGrimoire.Elab.tempBlock`), and gives the
place `x`. -/
def fillTemp (env : Env) (x : Name) (v : Value) : EvalM Ref := do
  let r ← lookupVar env x
  unless (← inspectRef r).empty do stuck s!"a temporary {x} filled twice"
  writeRef r v
  pure r

/-- The `Int` and the index of the place `p` of the variables `env` when
`p` is an element of an `Int` (#127). -/
def intElem (prog : Program) (env : Env) : Place → Option (Place × Expr)
  | .index q i => if placeTy prog env q == some .int then some (q, i) else none
  | _ => none

/-- The place `p` with each of its indices replaced by its value, which
`index` evaluates, outermost first, as the compiler does before it
evaluates an assigned value (#205). Once an index is evaluated, `locate`
locates the element it names, so that an index out of bounds stops the
run there, before any index after it is evaluated. An assignment
locates the element again once its value is evaluated (D-0002). -/
def fixIndices (index : Expr → EvalM Int) (locate : Place → EvalM Ref) : Place → EvalM Place
  | .var x => pure (.var x)
  | .field q f => do pure (.field (← fixIndices index locate q) f)
  | .index q i => do
    let q ← fixIndices index locate q
    let p := Place.index q (.int (← index i))
    let _ ← locate p
    pure p
  | .transferred q => do pure (.transferred (← fixIndices index locate q))

/-- The value of the assignment `p = e` of the variables `env`, and the
reference it is written to: the indices of `p` evaluated first, outermost
first (`fixIndices`), then the value, then `p` located again, as the
compiler does (#205, D-0002); into the element of an `Int`, the `Int`
located and the index evaluated as an operand first, then the value, and
the index read last and checked against 1 (#127). `locate`, `operand`,
`load` and `eval` locate a place, evaluate an operand, read it and
evaluate an expression. -/
def assignTo (prog : Program) (env : Env) (locate : Place → EvalM Ref)
    (operand : Expr → EvalM Operand) (load : Operand → EvalM Value) (eval : Expr → EvalM Value)
    (p : Place) (e : Expr) : EvalM (Value × Ref) := do
  -- A write through an alias needs its referent on entry. An in-place
  -- initializer on the right can legitimately destroy it before the store.
  if let some b := env.lookup (splitPlace p).1 then
    if b.alias then discard (readRef b.ref (elements := false))
  match intElem prog env p with
  | some (q, i) => do
    let r ← locate q
    let o ← operand i
    let v ← eval e
    let _ ← position 1 (← asInt (← load o))
    pure (v, r)
  | none => do
    let q ← fixIndices (fun i => do asInt (← eval i)) locate p
    let v ← eval e
    pure (v, ← locate q)

/-- `a and b`, or `a or b` when `isOr`: `b` runs only when `a` does not
decide. It gives the operand that decides, which a struct's `__bool__`
tests by reference, or a copy of it to a `var self` (#191), and
`truthOf` any other (#187): `a` copied, or moved out of its temporary,
which dies when `b` decides. A test of `a` that inference made gives a
`var self` a copy (`copiedTest`), and a temporary dies once copied.
`pre` dies once `a` is tested, after `post` when it decides; `b`
destroys what it uses. A subscript read late is read at once, its getter
called once, as one of a struct with no setter is (#211).
It is given how to evaluate an operand, `operand`, call the getter of a
subscript read late, `getter`, call a function, `call`, destroy a value,
`destroy`, destroy the values of places, `drop`, and evaluate an
expression, `eval`. -/
def logicWith (prog : Program) (operand : Expr → EvalM Operand)
    (getter : FunDecl → List Pending → List Place → List Place → List Place → EvalM Result)
    (call : FunDecl → List Arg → EvalM Result) (destroy : Value → EvalM Unit)
    (drop : List Place → EvalM Unit) (eval : Expr → EvalM Value) (isOr : Bool) (a b : Expr)
    (pre post : List Place) : EvalM Value := do
  let o ← match copiedTest prog a with
    | some (fd, e) => do
      let v ← match ← operand e with
        | .loc r => readRef r
        | .val v => do destroy v; pure v
        | .getter fd as p e q => do match ← getter fd as p e q with
          | .ref r => readRef r
          | .value v => do destroy v; pure v
      pure (Operand.val (← (← call fd [.value v]).read))
    | none => operand a
  let (v, r, temp) ← match o with
    | .getter fd as p e q => do
      match ← getter fd as p e q with
      | .ref r => pure (← readRef r, some r, false)
      | .value v@(.struct ..) | .value v@(.list _) => pure (v, some (← alloc v), true)
      | .value v => pure (v, none, false)
    | .loc r => do pure (← readRef r, some r, false)
    | .val v@(.struct ..) | .val v@(.list _) => do pure (v, some (← alloc v), true)
    | .val v => pure (v, none, false)
  let decides ← match v, r with
    | .struct s _, some r => do
      let some fd := (findStruct prog s).bind (findMethod · "__bool__")
        | stuck s!"a {s} with no __bool__"
      let arg := if fd.params.head?.any (·.conv == .owned) then Arg.value v else .place r
      pure ((← asBool (← (← call fd [arg]).read)) == isOr)
    | v, _ => do pure ((← asTruth v) == isOr)
  if decides then
    let skipped := if post.isEmpty then [] else tempsIn b
    let due := post.filter (!skipped.contains ·)
    let w ← match r with
      | some r => do
        let w ← if temp then take r else readRef r
        drop due
        pure w
      | none => do drop due; pure v
    drop pre
    pure w
  else
    if let (true, some r) := (temp, r) then destroy (← take r)
    drop pre
    eval b

end MojoGrimoire.Interp
