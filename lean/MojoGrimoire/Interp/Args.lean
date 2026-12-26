import MojoGrimoire.Interp.Operand
import MojoGrimoire.Interp.View
import MojoGrimoire.Interp.Writers
import MojoGrimoire.Core.TextLayout
import MojoGrimoire.Check.ErrorTypes

/-!
The argument and operand helpers of the evaluator
(`MojoGrimoire.Interp.Eval`) that need no evaluation of their own: the
order in which the values a call made die (#199), the write-backs of the
temporaries of the elements of `Int`s passed `mut` before they do (#222),
the text that `print` and `String` write, what `_ = e` evaluates, the helpers for values and places,
and `and` and `or`.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- What a function that gathers the arguments of `*xs` gives
(`MojoGrimoire.Core.gatherName`, #1917): a reference to a value that holds where
each of the arguments `args` of the call is, or for one element where it is. A copy that `T(copy=x)` makes is taken
out of its place (`MojoGrimoire.Interp.givesCopy`). -/
def gathered (fd : FunDecl) (args : List Arg) (fin : Result → List Arg → EvalM Unit) : EvalM Result := do
  if isCopyMaker fd.name then
    match args with
    | [.place r] => return .value (← take r)
    | [.value v] => return .value v
    | _ => pure ()
  let refs ← args.mapM fun
    | .place r | .temp r | .tempWith r _ _ => pure r
    | .value v => alloc v
  let r ← match fd.result, refs with
    | .array .., _ | _, [] => Result.ref <$> alloc (.struct fd.name (refs.map fun r => ("", .view r 0 0)))
    | _, r :: _ => pure (.ref r)
  fin r args
  pure r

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

/-- The hidden variables that each argument of a call fills: `filled` while
it is evaluated, in that order, and `shown` once every argument is, for the
list of a literal that a view shows (#1225). -/
structure CallTemps where
  filled : List (List Place)
  shown : List (List Place)

/-- What a call makes, in the order it makes it, whose arguments from the
`k`th are the pending arguments `ps`, and in each of which `hid` fills the
hidden variables it gives: for each argument, those hidden variables, then
the temporary it is evaluated into; then the temporaries of the subscripts
read late and the literals among them, which are read or made once every
argument is evaluated, by their `turns`. -/
def madeBy (k : Nat) (hid : CallTemps) (ps : List Pending) (turns : List Nat := []) : List Made :=
  let js := List.range (max hid.filled.length ps.length)
  js.flatMap (fun j => (hid.filled[j]?.getD []).map .hidden ++
    if ps[j]? matches some (.arg (.temp _)) then [.arg (j + k)] else []) ++
  (inTurn turns js).flatMap fun j => (hid.shown[j]?.getD []).map .hidden ++
    if ps[j]? matches some (.temp _) | some (.literal _ none) then [.arg (j + k)] else []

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

/-- The function that destroys a value of the struct `s` that it takes. -/
def destroyerCall (s : Name) : FunDecl :=
  ⟨"$destroy", [⟨.owned, "self", .struct s⟩], .noneType, [.drop (.var "self")], none, false⟩

/-- Destroys the value `v`, each struct with `call` (`destroyerCall`): the
elements of a list or an array in order. -/
def destroyWith (call : GetterCall) : Value → EvalM Unit
  | .struct s fs => do let _ ← call (destroyerCall s) [.arg (.value (.struct s fs))] [] [] []
  | .list vs _ => vs.toList.attach.forM fun ⟨v, _⟩ => destroyWith call v
  | _ => pure ()
decreasing_by simp only [Value.list.sizeOf_spec]; have := Value.sizeOf_elem ‹_›; omega

/-- Destroys the values `vs`, temporaries that a write made, the last
made first (#199). -/
def destroyWritten (call : GetterCall) (vs : List Value) : EvalM Unit :=
  vs.reverse.forM (destroyWith call)

/-- The values that a call writes, once they are evaluated: a text that the
program holds, or a value with whether a literal made it, or none when it is
only read. -/
abbrev Written := String ⊕ (Value × Option Bool)

/-- The arguments of `print`, `String` or a `write`, given `operand`, which
evaluates an operand, and `load`, which reads one: the
operands are evaluated in order and then read (`loadFirst`, with `call`
for the getters), a place without a copy of the value in it. A view owns none
of the elements that it shows. -/
def writtenArgs (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (args : List Expr) (call : GetterCall) : EvalM (List Written) := do
  let os ← args.mapM fun
    | .str t => pure (Sum.inl t)
    | a => do pure (Sum.inr (← operand a))
  let late := fun | Sum.inr (o : Operand) => o.rank | .inl _ => 2
  loadFirst late (fun
    | .inl t => pure (Sum.inl t)
    | .inr (.loc r) => do pure (.inr ((← shownList (← readRef r)).narrow, none))
    | .inr o => do
      let made ← load o
      let v := (← shownList made).narrow
      pure (.inr (v, if made matches .view .. then none else some (o matches .literal ..)))) os
    (stage := fun
      | .inr o => do pure ((← stageWith call o).map Sum.inr)
      | .inl _ => pure none)

/-- The values among `vs` that the arguments made, temporaries that die once
their text is written (#1333), in the order in which they were made: a literal
is built once every argument is evaluated. -/
def writtenTemps (vs : List Written) : List Value :=
  let made (literal : Bool) := vs.filterMap fun
    | .inr (v, some l) => if l == literal then some v else none
    | _ => none
  made false ++ made true

/-- The value `v` as what is written of it: a text that the program holds is
one. -/
def Written.value : Written → Value
  | .inl t => .string t
  | .inr (v, _) => v

/-- Render the arguments of `String` separately (`writtenArgs`): each
writes its text, with `call` for the writers of structs (`writtenText`), to a
writer of the kind `sink`. For a `String` they are all counted first, and written
through a buffer if the text gets long (`countedLong`), but a t-string alone is
not counted (`TextLayout.single`). Also the values that the arguments made
(`writtenTemps`). -/
def writtenParts (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (args : List Expr) (call : GetterCall) (sink : Sink) :
    EvalM ((String → String → String) × List Value) := do
  let (layout, args) := splitLayout args
  let vs ← writtenArgs operand load args call
  let long ← if sink != .text then pure true else
    if layout.any (·.single args) then pure false else countedLong call 0 (vs.map Written.value)
  let parts ← vs.mapM fun v => writtenText call (if long && sink == .text then .buffer else sink) v.value
  let written (sep stop : String) := (layout.getD {}).text sep stop parts
  pure (written, writtenTemps vs)

/-- Writes the arguments of a `print` to the descriptor `d` as a line (`writeLine`), with
a space between them and a line feed after the last where no argument gives these. Gives
the values that the arguments made (`writtenTemps`). -/
def writtenLine (operand : Expr → EvalM Operand) (load : Operand → EvalM Value)
    (args : List Expr) (call : GetterCall) (d : Nat) : EvalM (List Value) := do
  let (layout, args) := splitLayout args
  let vs ← writtenArgs operand load args call
  writeLine call d (((layout.getD {}).order (.inl " ") (.inl "\n") vs).map Written.value)
  pure (writtenTemps vs)

/-- Runs the declaration of the variable `x` of type `t`, given `eval`,
which evaluates its initializer, and `blank`, its value without one: the
variable is bound to a new cell that holds the value. -/
def declareWith (eval : Expr → EvalM Value) (blank : EvalM Value) (env : Env) (x : Name) (t : Ty)
    (init : Option Expr) : EvalM Env := do
  let v ← match init with
    | some e => eval e
    | none => blank
  pure ((x, ⟨← allocAs t v.narrow, true, t, false, none⟩) :: env)

/-- Whether the result of the expression statement `e` dies before the temporaries that `e` made:
a call that may raise gives its result only once it is done, after they died. -/
def diesFirst (prog : Program) (env : Env) (e : Expr) : Bool :=
  !raisesAtTop prog (placeTy prog env) e

/-- Runs `_ = e`. A place runs its indices without requesting storage for
a computed result, and what dies after it is destroyed then. Any other expression gives a value to destroy or a
reference to leave intact (#250). -/
def discardWith (resolve : Place → EvalM Result) (result : Expr → EvalM Result)
    (destroy : Value → EvalM Unit) : Expr → EvalM Unit
  | .place p => do let _ ← resolve p
  | .withDrops (.place p) pre early post => do
    let _ ← resolve p
    discard (result (.withDrops (.int 0) pre early post))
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
semantics. A variable moved out at its last use is a transfer
(`Expr.asTransfer`, #1594). -/
def explicitBuiltinCopy (prog : Program) (env : Env) : Expr → Expr
  | e@(.method p "copy" []) =>
    match placeTy prog env p with
    | none => e
    | some t =>
      let declared := match t with
        | .struct s => ((findStruct prog s).bind (findMethod · "copy")).isSome
        | _ => false
      if !declared && (methodSig prog t "copy" 0).isOk then .copy p else e
  | e => e.asTransfer

/-- The value of a result. A returned reference is read, with a choice
of whether to read the elements of a list too. -/
def Result.read (result : Result) (elements := true) : EvalM Value :=
  match result with
  | .value v => pure v
  | .ref r => readRef r elements

/-- The value that a `var` parameter or a variable takes of a result: a copy, by
`copy`, of what a returned reference names. -/
def Result.taken (result : Result) (copy : Value → EvalM Value) : EvalM Value :=
  match result with
  | .value v => pure v
  | .ref r => do copy (← readRef r)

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
def listMethodOn (r : Ref) (es : Storage Value) (cap : Nat) (m : Name) (vs : List Value) : EvalM Result := do
  match m, vs with
  | "append", [v] => do
    writeRef r (.refilled es cap (es.push v) (grownCapacity cap (es.length + 1)))
    pure (.value .none)
  | "pop", [] => do
    let some v := es[es.length - 1]? | fail .indexOutOfBounds
    let w ← readValue v
    writeRef r (.list (es.take (es.length - 1)) cap)
    pure (.value w)
  | "pop", [k] => do
    let j ← position es.length (← asInt k)
    let some v := es[j]? | fail .indexOutOfBounds
    let w ← readValue v
    writeRef r (.refilled es cap (.ofList (es.toList.eraseIdx j)))
    pure (.value w)
  | m, [v] => match BinOp.ofMethod m, concatLength m, v with
    | some op, _, _ => do pure (.value (← binary op (.list es cap) v))
    | none, some _, .list fs width => do
      let .list es _ ← take r | stuck "concat on a value that is not an array"
      pure (.value (Value.list (es.append fs.toList) (cap + width)))
    | none, _, _ => stuck s!"unknown list method {m}"
  | _, _ => stuck s!"unknown list method {m}"

/-- The binding of the variable `x`. -/
def lookupVar (env : Env) (x : Name) : EvalM Ref := do
  let some b := env.lookup x | stuck s!"unknown variable {x}"
  pure b.ref

/-- Moves the value `v` of a temporary into its hidden variable `x`, which
its declaration left blank (`MojoGrimoire.Elab.tempBlock`), and gives the
place `x`. The condition of a loop fills it at each test: whatever value it held
was destroyed, unless it is a pointer, which is never destroyed. -/
def fillTemp (env : Env) (x : Name) (v : Value) : EvalM Ref := do
  let r ← lookupVar env x
  let old ← inspectRef r
  unless old.empty || old matches .pointer _ do stuck s!"a temporary {x} filled twice"
  writeRef r v
  pure r

/-- The `Int` and the index of the place `p` of the variables `env` when
`p` is an element of an `Int` (#127). -/
def intElem (prog : Program) (env : Env) : Place → Option (Place × Expr)
  | .index q i => if (placeTy prog env q).any (·.isNum) then some (q, i) else none
  | _ => none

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
        | .last r drops => do let v ← readRef r; drop drops; pure v
        | .literal .. | .moved .. | .apart .. | .intElem .. => do let v ← force o; destroy v; pure v
      pure (Operand.val (← (← call fd [.value v]).read))
    | none => operand a
  let (v, r, temp) ← match o with
    | .getter fd as p e q => do
      match ← getter fd as p e q with
      | .ref r => pure (← readRef r, some r, false)
      | .value v@(.struct ..) | .value v@(.list ..) | .value v@(.string _) => pure (v, some (← alloc v), true)
      | .value v => pure (v, none, false)
    | .loc r => do pure (← readRef r, some r, false)
    | .literal .. | .moved .. | .last .. | .apart .. | .intElem .. => do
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
