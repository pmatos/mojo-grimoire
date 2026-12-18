import MojoGrimoire.Interp.Operand

/-!
The argument and operand helpers of the evaluator
(`MojoGrimoire.Interp.Eval`) that need no evaluation of their own: the
order in which the values a call made die (#199), the write-backs of the
temporaries of the elements of `Int`s passed `mut` before they do (#222),
the text that `print` and `String` write, what `_ = e` evaluates, the helpers for values and places, the
indices of an assigned place, evaluated before its value, and `and` and
`or`.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- A value that a call makes and destroys once it returns, after the
values that its `early` drops destroy: the temporary passed as its `i`th
argument, or a hidden variable that elaboration gives a temporary origin
argument made in its arguments (#80). -/
inductive Made where
  | arg (i : Nat)
  | hidden (p : Place)

/-- The number in a hidden variable's name, or 0 for any other place. -/
def tempNumber : Place → Nat
  | .var x => ((x.drop 1).toNat?).getD 0
  | _ => 0

/-- The hidden variables `ps` in the order they are filled, by the numbers
of their names. A subscript that Mojo reads late is filled once the
arguments after it are evaluated, and so it is numbered after them (#378). -/
def fillOrder (ps : List Place) : List Place :=
  List.mergeSort ps fun a b => tempNumber a ≤ tempNumber b

/-- What a call makes, in the order it makes it, whose arguments from the
`k`th are the pending arguments `ps`, and in each of which `hid` fills the
hidden variables it gives: for each argument, those hidden variables, then
the temporary it is evaluated into; then the temporaries of the subscripts
read late among them, which are read once every argument is evaluated. -/
def madeBy (k : Nat) (hid : List (List Place)) (ps : List Pending) : List Made :=
  (List.range (max hid.length ps.length)).flatMap (fun j =>
    (hid[j]?.getD []).map .hidden ++ if ps[j]? matches some (.arg (.temp _)) then [.arg (j + k)] else []) ++
  (ps.zipIdx k).filterMap fun (p, i) => if p matches .temp _ | .literal _ none then some (.arg i) else none

/-- Writes back the temporaries of the elements of `Int`s passed `mut`, the
last argument first, as the compiler does once the call returns (#222): the
value in the temporary into the base location saved when the argument was
evaluated. -/
def writeBacks : List Arg → EvalM Unit
  | [] => pure ()
  | a :: as => do
    writeBacks as
    match a with
    | .tempBack base r => do writeRef base (← readRef r)
    | _ => pure ()

/-- Destroys, the last made first, as the compiler does (#199), what a call
made (`made`): the temporaries among its arguments `args` with `destroy`,
and the hidden variables with `drop`. It first writes the temporaries of the
elements of `Int`s passed `mut` back (`writeBacks`), after the call. -/
def dropMade (destroy : Value → EvalM Unit) (drop : Place → EvalM Unit) (args : List Arg)
    (made : List Made) : EvalM Unit :=
  match args, made with
  | [], [] => pure ()
  | _, _ => do
    writeBacks args
    made.reverse.forM fun
      | .arg i => match args[i]? with
        | some (.temp r) => destroyRef r destroy
        | _ => pure ()
      | .hidden p => drop p

/-- When no argument is the temporary of an element of an `Int`, writing the
temporaries back changes nothing. -/
theorem writeBacks_eq_pure : ∀ (as : List Arg),
    (∀ a ∈ as, ∀ base r, a ≠ .tempBack base r) → writeBacks as = pure ()
  | [], _ => rfl
  | a :: as, hb => by
    have ih : writeBacks as = pure () :=
      writeBacks_eq_pure as (fun b mem base r => hb b (List.mem_cons_of_mem _ mem) base r)
    cases a with
    | place r | value v | temp r =>
      simp [writeBacks, ih]
    | tempBack base r => exact absurd rfl (hb _ (by simp) base r)

/-- When no argument is the temporary of an element of an `Int`, dropping
what a call made writes nothing back: it destroys the temporaries among
its arguments and the hidden variables it made, the last made first. -/
theorem dropMade_eq (destroy : Value → EvalM Unit) (drop : Place → EvalM Unit) :
    ∀ (args : List Arg) (made : List Made), (∀ a ∈ args, ∀ b r, a ≠ .tempBack b r) →
      dropMade destroy drop args made = made.reverse.forM fun
        | .arg i => match args[i]? with
          | some (.temp r) => destroyRef r destroy
          | _ => pure ()
        | .hidden p => drop p
  | [], [], _ => rfl
  | [], _ :: _, _ => by simp [dropMade, writeBacks]
  | _ :: _, [], noBack => by simp [dropMade, writeBacks_eq_pure _ noBack]
  | _ :: _, _ :: _, noBack => by simp [dropMade, writeBacks_eq_pure _ noBack]

/-- Render the arguments of `print` or `String` separately, given
`operand`, which evaluates an operand, and `load`, which reads one: the
operands are evaluated in order and then read (`loadFirst`, with `call`
for the getters), and a string literal is written as it is. -/
def writtenParts (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (args : List Expr) (call : GetterCall) : EvalM (List String) := do
  let os ← args.mapM fun
    | .str t => pure (Sum.inl t)
    | a => do pure (Sum.inr (← operand a))
  let late := fun | Sum.inr (o : Operand) => o.rank | .inl _ => 2
  loadFirst late (fun
    | .inl t => pure t
    | .inr o => do pure (Value.narrow (← load o)).show) os
    (stage := fun
      | .inr o => do pure ((← stageWith call o).map Sum.inr)
      | .inl _ => pure none)

/-- Runs the declaration of the variable `x` of type `t`, given `eval`,
which evaluates its initializer, and `blank`, its value without one: the
variable is bound to a new cell that holds the value. -/
def declareWith (eval : Expr → EvalM Value) (blank : EvalM Value) (env : Env) (x : Name) (t : Ty)
    (init : Option Expr) : EvalM Env := do
  let v ← match init with
    | some e => eval e
    | none => blank
  pure ((x, ⟨← alloc v.narrow, true, t, false⟩) :: env)

/-- Runs `_ = e`. A place runs its indices without requesting storage for
a computed result. Any other expression gives a value to destroy or a
reference to leave intact (#250). -/
def discardWith (resolve : Place → EvalM Result) (result : Expr → EvalM Result)
    (destroy : Value → EvalM Unit) : Expr → EvalM Unit
  | .place p => do let _ ← resolve p
  | e => do if let .value v ← result e then destroy v

/-- Runs the typed discard `_: T = e` as `_ = e` (`discardWith`), with a
literal that `result` builds as a declaration does, and `_: T` as
nothing: neither binds `_` (#401). -/
def discardDeclWith (resolve : Place → EvalM Result) (result : Expr → EvalM Result)
    (destroy : Value → EvalM Unit) (env : Env) : Option Expr → EvalM Env
  | some e => do discardWith resolve result destroy e; pure env
  | none => pure env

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

/-- The value of a result. A returned reference is read, with a choice
of whether to read the elements of a list too. -/
def Result.read (result : Result) (elements := true) : EvalM Value :=
  match result with
  | .value v => pure v
  | .ref r => readRef r elements

/-- What a call gives that its caller owns: the value it returns, or
nothing for a reference. -/
def Result.owned : Result → Value
  | .value v => v
  | .ref _ => .none

/-- The value of an integer argument. Narrow a literal to 64 bits. -/
def asInt : Value → EvalM Int
  | .int n => pure n
  | .intLit n => pure (wrap n)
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
      if fd.params.head?.any (fun p => p.conv == .owned || p.conv == .deinit) then some (fd, x) else none

/-- Calls the method `m` of the list at `r` with the values `vs` of its
arguments: `append` adds its element at the end, and `pop` takes out the
last element, or the one at its index, and gives it. `concat`, which only
an array has (`concatLength`, #912), moves the array out of `r` and gives
it with the elements of its argument after its own. -/
def listMethodOn (r : Ref) (es : List Value) (cap : Nat) (m : Name) (vs : List Value) : EvalM Result := do
  match m, vs with
  | "append", [v] => do
    writeRef r (.list (es ++ [v.narrow]) (grownCapacity cap (es.length + 1)))
    pure (.value .none)
  | "pop", [] => do
    let some v := es.getLast? | fail .indexOutOfBounds
    let w ← readValue v
    writeRef r (.list es.dropLast cap)
    pure (.value w)
  | "pop", [k] => do
    let j ← position es.length (← asInt k)
    let some v := es[j]? | fail .indexOutOfBounds
    let w ← readValue v
    writeRef r (.list (es.eraseIdx j) cap)
    pure (.value w)
  | m, [v] => match BinOp.ofMethod m, concatLength m, v with
    | some op, _, _ => do pure (.value (← binary op (.list es cap) v))
    | none, some _, .list fs width => do
      let .list es _ ← take r | stuck "concat on a value that is not an array"
      pure (.value (Value.list (es ++ fs) (cap + width)).narrow)
    | none, _, _ => stuck s!"unknown list method {m}"
  | _, _ => stuck s!"unknown list method {m}"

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
locates the element again once its value is evaluated. -/
def fixIndices (index : Expr → EvalM Int) (locate : Place → EvalM Ref) : Place → EvalM Place
  | .var x => pure (.var x)
  | .deref x e => pure (.deref x e)
  | .field q f => do pure (.field (← fixIndices index locate q) f)
  | .index q i => do
    let q ← fixIndices index locate q
    let p := Place.index q (.int (← index i))
    let _ ← locate p
    pure p
  | .transferred q => do pure (.transferred (← fixIndices index locate q))

/-- The value `e` of an assignment with the drops of its target place `p`
replaced by drops of the place `q` that the indices name once they are
evaluated: an assignment evaluates its indices once, so the value it builds
in place destroys the element they name, not a place evaluated again
(#309). Only the value's own drops change, not those of its operands. -/
def locatedDrops (p q : Place) : Expr → Expr
  | .withDrops e pre early post =>
    .withDrops (locatedDrops p q e) (pre.map fun r => if r == p then q else r)
      (early.map fun r => if r == p then q else r) (post.map fun r => if r == p then q else r)
  | e => e

/-- A list of places keeps its places when each is replaced by `p` if it is
`p`. -/
theorem mapTarget (p : Place) (ps : List Place) :
    (ps.map fun r => if r == p then p else r) = ps := by
  induction ps with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, ih]
    by_cases hb : (r == p) = true
    · have hr : r = p := (Place.beq_iff r p).mp hb
      subst hr
      simp
    · simp [hb]

/-- An assignment whose indices name its own place keeps its value's
drops. -/
theorem locatedDrops_self (p : Place) (e : Expr) : locatedDrops p p e = e := by
  match e with
  | .withDrops e pre early post =>
    simp only [locatedDrops, locatedDrops_self p e, mapTarget p pre, mapTarget p early,
      mapTarget p post]
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .call _ _ | .method _ _ _
  | .unary _ _ | .binary _ _ _ | .list _ _ | .listInit _ _ | .temp _ _ | .funRef _
  | .callValue _ _ _ => rfl
termination_by structural e

/-- The value of the assignment `p = e` of the variables `env`, and the
reference it is written to: the indices of `p` evaluated first, outermost
first (`fixIndices`), then the value, whose drop of `p` names the evaluated
place (`locatedDrops`), then `p` located again, as the compiler does
(#205); into the element of an `Int`, the `Int` located and the
index evaluated as an operand first, then the value, a literal of one `Int`
built at once, and both read as the operands of a setter, the value first
(`loadFirst`, with `call` for the getters), the index checked against 1
(#127, #1582). `locate`, `operand`, `load` and `eval`
locate a place, evaluate an operand, read it and evaluate an expression,
and `value` evaluates the value, which initializes the place where it
stands (`MojoGrimoire.Interp.standingOperand`, #1397). -/
def assignTo (prog : Program) (env : Env) (locate : Place → EvalM Ref)
    (operand : Expr → EvalM Operand) (load : Operand → EvalM Value) (eval : Expr → EvalM Value)
    (value : Expr → EvalM Value) (call : GetterCall) (p : Place) (e : Expr) :
    EvalM (Value × Ref) := do
  -- A write through an alias needs the part of its referent that it writes
  -- on entry, whose other parts may have died (#917). An in-place
  -- initializer on the right can legitimately destroy it before the store.
  let (x, fields) := splitPlace p
  if (env.lookup x).any (·.alias) then
    -- Locate the field prefix with the same steps as the write, including
    -- a list length, without evaluating any subscript twice.
    discard (readRef (← locate (partPlace x fields)) (elements := false))
  match intElem prog env p with
  | some (q, i) => do
    let r ← locate q
    let o ← operand i
    let w ← if e matches .list .int [_] then .val <$> value e else operand e
    let [v, k] ← loadFirst Operand.rank load [w, o] (stage := stageWith call)
      | stuck "two operands"
    let _ ← position 1 (← asInt k)
    pure (v, r)
  | none => do
    let q ← fixIndices (fun i => do asInt (← eval i)) locate p
    let v ← value (locatedDrops p q e)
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
It is given how to evaluate an operand, `operand`, read one at once,
`force`, call the getter of a subscript read late, `getter`, call a
function, `call`, destroy a value, `destroy`, destroy the values of
places, `drop`, and evaluate an expression, `eval`. -/
def logicWith (prog : Program) (operand : Expr → EvalM Operand)
    (force : Operand → EvalM Value)
    (getter : FunDecl → List Pending → List Place → List Place → List Place → EvalM Result)
    (call : FunDecl → List Arg → EvalM Result) (destroy : Value → EvalM Unit)
    (drop : List Place → EvalM Unit) (eval : Expr → EvalM Value) (isOr : Bool) (a b : Expr)
    (pre post : List Place) : EvalM Value := do
  let o ← match copiedTest prog a with
    | some (fd, e) => do
      let o ← operand e
      let v ← match o with
        | .loc r => readRef r
        | .val v => do destroy v; pure v
        | .getter fd as p e q => do match ← getter fd as p e q with
          | .ref r => readRef r
          | .value v => do destroy v; pure v
        | .literal _ _ | .moved _ | .intElem .. => do let v ← force o; destroy v; pure v
      pure (Operand.val (← (← call fd [.value v]).read))
    | none => operand a
  let (v, r, temp) ← match o with
    | .getter fd as p e q => do
      match ← getter fd as p e q with
      | .ref r => pure (← readRef r, some r, false)
      | .value v@(.struct ..) | .value v@(.list ..) | .value v@(.string _) => pure (v, some (← alloc v), true)
      | .value v => pure (v, none, false)
    | .loc r => do pure (← readRef r, some r, false)
    | .literal _ _ | .moved _ | .intElem .. => do
      let v ← force o
      match v with
      | .struct .. | .list .. | .string _ => pure (v, some (← alloc v), true)
      | v => pure (v, none, false)
    | .val v@(.struct ..) | .val v@(.list ..) | .val v@(.string _) => do pure (v, some (← alloc v), true)
    | .val v => pure (v, none, false)
  let decides ← match v, r with
    | .struct s _, some r => do
      let some fd := (findStruct prog s).bind (findMethod · "__bool__")
        | stuck s!"a {s} with no __bool__"
      let arg := if fd.params.head?.any (fun p => p.conv == .owned || p.conv == .deinit) then Arg.value v else .place r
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
