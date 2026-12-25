import MojoGrimoire.Check.BitCopies
import MojoGrimoire.Core.LoopNames
import MojoGrimoire.Interp.ListMethods
import MojoGrimoire.Interp.Loop
import MojoGrimoire.Interp.RegisterArgs
import MojoGrimoire.Interp.Release
import MojoGrimoire.Interp.Pointer
import MojoGrimoire.Interp.UnsetElements

/-!
A method call on a place, and the copies and moves that run a struct's own
copy or move initializer (#1594, `tests/sweep/transfers/README.md`).

Evaluation passes its own functions as `Evaluators`, so that calls
and initializers run inside its recursion.

A copy of a value whose struct declares a copy initializer,
`__init__(out self, *, copy: Self)`, runs it with `copy` borrowing the
value. A move of a value whose struct declares a move initializer,
`__init__(out self, *, deinit move: Self)`, runs it with `move` taking the
value, whose destructor then does not run. A struct with neither copies
or moves its fields one by one, and so a list its elements: each field or
element with its own initializer runs it.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The functions of evaluation that a method call and the initializers
use: locating a place, evaluating an expression, an operand and loading
it, calling a getter read late, destroying a value, dropping places,
calling a function with what to do once it returns, evaluating and
loading arguments, and reading an iterable. -/
structure Evaluators where
  placeRef : Place → EvalM Ref
  expr : Expr → EvalM Value
  operand : Expr → EvalM Operand
  load : Operand → EvalM Value
  getter : GetterCall
  destroy : Value → EvalM Unit
  dropAll : List Place → EvalM Unit
  call : FunDecl → List Arg → (Result → List Arg → EvalM Unit) → (List Arg → EvalM Unit) → EvalM Result
  args : List Param → List Expr → EvalM (List Pending)
  loadArgs : List Pending → EvalM (List Arg)
  listArg : Expr → EvalM Value

/-- The evaluators of a run out of fuel: each stops it with `outOfFuel`. -/
def Evaluators.outOfFuel : Evaluators :=
  ⟨fun _ => fail .outOfFuel, fun _ => fail .outOfFuel, fun _ => fail .outOfFuel,
    fun _ => fail .outOfFuel, fun _ _ _ _ _ => fail .outOfFuel, fun _ => fail .outOfFuel,
    fun _ => fail .outOfFuel, fun _ _ _ _ => fail .outOfFuel, fun _ _ => fail .outOfFuel,
    fun _ => fail .outOfFuel, fun _ => fail .outOfFuel⟩

/-- Runs the initializer `fd` of the struct `sd` with the argument `a`
after `self`, and gives the value it builds. -/
def runInit (prog : Program) (fuel : Nat) (ev : Evaluators) (sd : StructDecl) (fd : FunDecl)
    (a : Arg) : EvalM Value := do
  let self ← alloc (← emptyStruct prog fuel sd)
  let _ ← ev.call (initReturns fd) [.place self, a] (fun _ _ => pure ()) fun _ => pure ()
  take self

/-- The value that copying `v` gives, `depth` levels down: a struct with a
copy initializer runs it on a borrow of `v`; a struct without one copies
its fields, and a list its elements. -/
def copyValue (prog : Program) (fuel : Nat) (ev : Evaluators) : Nat → Value → EvalM Value
  | 0, v => pure v
  | depth + 1, v => match v with
    | .struct s fs => match dataStruct prog s with
      | some sd => match sd.copyInit with
        | some fd => do
          let borrowed ← alloc v
          let made ← runInit prog fuel ev sd fd (.place borrowed)
          writeRef borrowed .uninit
          pure made
        | none => do
          pure (.struct s (← fs.mapM fun (f, w) => do pure (f, ← copyValue prog fuel ev depth w)))
      | none => ownMemory v
    | .list es c => do pure (.list (.ofList (← es.toList.mapM (copyValue prog fuel ev depth))) c)
    | v => pure v

/-- The value that moving `v` gives, `depth` levels down: a struct with a
move initializer runs it, which takes `v`; a struct without one moves its
fields. An array, of the type `t`, moves its elements, which it holds itself,
and so does what holds a value for its struct (`heldInside`). A list moves as a
whole. -/
def moveValue (prog : Program) (fuel : Nat) (ev : Evaluators) : Nat → Option Ty → Value → EvalM Value
  | 0, _, v => pure v
  | depth + 1, t, v => match v with
    | .struct s fs => match dataStruct prog s with
      | some sd => match sd.moveInit with
        | some fd => runInit prog fuel ev sd fd (.value v)
        | none => do
          pure (.struct s (← fs.mapM fun (f, w) => do
            pure (f, ← moveValue prog fuel ev depth ((sd.fields.lookup f).map (heldInside f)) w)))
      | none => pure v
    | .list es c => match t with
      | some (.array u _) => do pure (.list (.ofList (← es.toList.mapM (moveValue prog fuel ev depth (some u)))) c)
      | _ => pure v
    | v => pure v

/-- Whether the program declares a copy initializer, or a move
initializer: without one, a copy or a move is the value itself. -/
def ownsInits (prog : Program) (copy : Bool) : Bool :=
  declaresInit prog copy

/-- `copyValue` as deep as the fuel, when the program has a copy initializer.
Without one the copy differs only in its memory. -/
def copied (prog : Program) (fuel : Nat) (ev : Evaluators) (v : Value) : EvalM Value :=
  if ownsInits prog true then copyValue prog fuel ev fuel v else ownMemory v

/-- `moveValue` of a value of the type `t` as deep as the fuel, when the program
has a move initializer. -/
def moved (prog : Program) (fuel : Nat) (ev : Evaluators) (t : Option Ty) (v : Value) : EvalM Value :=
  if ownsInits prog false then moveValue prog fuel ev fuel t v else pure v

/-- `moved` for an element of a list or an array of the type `t`. -/
def movedElement (prog : Program) (fuel : Nat) (ev : Evaluators) (t : Option Ty) (v : Value) :
    EvalM Value :=
  moved prog fuel ev (t.map seqElem) v

/-- The value of a literal of the type `t`, whose elements are the operands `os`:
each moves into it (`literalValue`). -/
def literalOf (prog : Program) (fuel : Nat) (ev : Evaluators) (t : Option Ty) (os : List Operand) : EvalM Value :=
  literalValue (movedElement prog fuel ev t) ev.load os

/-- The new list `List[T](e)` of copies of the elements of `e` (`listSource`),
which it borrows, with elements of the type `t`: each element is copied, then
moved three times on its way into the list. A value that `e` makes dies once the
list is done, after a list to `discard`. -/
def listFrom (prog : Program) (fuel : Nat) (ev : Evaluators) (e : Expr) (t : Option Ty := none)
    (discard := false) : EvalM Value := do
  let (source, made) ← match e with
    | .place _ => do pure (← ev.listArg e, none)
    | e => do match ← loadResult ev.load ev.getter (← ev.operand e) with
      | .ref r => do pure (← readRef r, none)
      | .value v => pure (v, some v)
  let move := moved prog fuel ev t
  let v ← match ← listSource fuel (fun _ => pure source) e with
    | .list es cap => do
      let es ← if ownsInits prog true || ownsInits prog false then
          .ofList <$> es.toList.mapM fun v => do move (← move (← move (← copied prog fuel ev v)))
        else pure es
      ownMemory (.list es cap)
    | v => pure v
  if discard then ev.destroy v
  made.forM ev.destroy
  pure (if discard then .none else v)

/-- Whether evaluating `e` takes a value out of a place: a transfer `p^`,
a variable moved at its last use (`Expr.asTransfer`), or the next element
an owned traversal removes from its list, or a case of a `match` from the
value that holds it (`$takeFirst`, #1594, #1810), with or without the places
that die around it. A loop that made the element itself only names it
(#1825). -/
def takesValue : Expr → Bool
  | e@(.withDrops e' ..) => e.asTransfer matches .transfer _ || takesValue e'
  | .method (.transferred _) "$takeFirst" _ => false
  | .method _ "$takeFirst" _ => true
  | e => e.asTransfer matches .transfer _

/-- The value `v` that a declaration, an assignment or a `return` gives
its destination from `e`: moved there when `e` takes it out of a place
(`takesValue`), once the places that die at `e` have died, and as is,
with no move, when `e` makes it. -/
def movedFrom (prog : Program) (fuel : Nat) (ev : Evaluators) (env : Env) (e : Expr) (v : Value) :
    EvalM Value :=
  if !takesValue e then pure v else
  let t := match e.asTransfer with
    | .transfer p => placeTy prog env p
    | _ => none
  moved prog fuel ev t v

/-- The value `v` of `e` as the variable `x` holds it once it is declared
(`movedFrom`). A hidden variable that stands for a parameter (`turnMark`), for the
whole of what a case takes apart, or for a variable that a pattern in `[…]` takes
apart, takes it with no move of its own. -/
def bound (prog : Program) (fuel : Nat) (ev : Evaluators) (env : Env) (x : Name) (e : Expr) (v : Value) :
    EvalM Value :=
  let whole := isHeldSequence x && e.asTransfer matches .transfer (.var _)
  if isTakenWhole x || whole || x.startsWith turnMark then pure v else movedFrom prog fuel ev env e v

/-- Whether the operation at the top of `e` is a call that returns a
reference, where `tyOf` gives the type of a place. -/
def refersAtTop (prog : Program) (tyOf : Place → Option Ty) : Expr → Bool
  | .withDrops e .. => refersAtTop prog tyOf e
  | .call f _ => (callSig prog f).toOption.any (·.origin.isSome)
  | .method p m es => ((tyOf p).bind (methodSig prog · m es.length |>.toOption)).any (·.origin.isSome)
  | _ => false

/-- Whether the operation at the top of `e` runs while `p` holds its value:
values die between it and the store (`beforeStore` of the elaboration), `p`
dies once it is done, or its receiver or an argument of it is a transfer
of `p` or of a part of it, which hands the value over where it is. When the
call returns a reference (`refers`), only the first holds `p`: the others
end before the copy is made. -/
def heldAtTop (p : Place) (refers : Bool) : Expr → Bool
  | .withDrops (.withDrops _ [] [] []) _ _ [] => true
  | .withDrops e _ early post => !refers && ((early ++ post).contains p || heldAtTop p refers e)
  | .method (.transferred q) _ es => !refers && (overlaps p q || given es)
  | .call _ es | .callValue _ _ es | .method _ _ es => !refers && given es
  | _ => false
where
  given (es : List Expr) : Bool := es.any fun
    | .transfer q => overlaps p q
    | _ => false

/-- Stores the value `v` that the assignment `p = e` makes into its target
`r`, and then destroys the value that `r` held, if any. The value is built in
its target, with no move, unless `e` takes it out of a place (`takesValue`),
or is a call that may raise and gives a value (`raisesAtTop`), but that of
`__next__` in a loop (`isNextElement`), or the target
held its old value until `e` was done, as in `a = f(a)` and `a = f(a^)`
(`heldAtTop`): it then moves there last. A bit copy (`bitCopied`) through the
reference that a call returns never moves: the store makes it in the target. -/
def storeMoved (prog : Program) (fuel : Nat) (ev : Evaluators) (env : Env) (p : Place) (e : Expr)
    (v : Value) (r : Ref) : EvalM Unit := do
  let old ← inspectRef r
  writeRef r v.narrow
  unless old.empty || (← keepsBytes r old) do ev.destroy old
  let refers := refersAtTop prog (placeTy prog env) e
  let t := placeTy prog env p
  if ownsInits prog false && (takesValue e || !old.empty || heldAtTop p refers e ||
      !refers && raisesAtTop prog (placeTy prog env) e && !isNextElement p) && !(refers && t.any (bitCopied prog)) then
    writeRef r (← moved prog fuel ev t (← take r))

/-- The result of an operation that may raise, after which the values in `pre`
die, and those in `ends`, which only an error still needed, if they are there. -/
def endHeld (ev : Evaluators) (result : EvalM Result) (pre ends : List Place) : EvalM Result := do
  let r ← result
  ev.dropAll pre
  ends.forM fun p => do dropPresent (← ev.placeRef p) ev.destroy
  pure r

/-- Runs `p = p`, or `p = p^`: nothing is copied or destroyed, and the value
moves out of the place `p` and back. -/
def storeSelf (prog : Program) (fuel : Nat) (ev : Evaluators) (env : Env) (p : Place) : EvalM Unit := do
  let r ← ev.placeRef p
  let t := placeTy prog env p
  writeRef r (← moved prog fuel ev t (← moved prog fuel ev t (← take r)))

/-- The struct `v` that a fieldwise construction of `sd` builds: each field's
value moved into it, as the synthesized initializer moves its
arguments. -/
def fieldsMoved (prog : Program) (fuel : Nat) (ev : Evaluators) (sd : StructDecl) : Value → EvalM Value
  | .struct s fs => do
    pure (.struct s (← fs.mapM fun (f, w) => do pure (f, ← moved prog fuel ev (sd.fields.lookup f) w)))
  | v => pure v

/-- Constructs the struct `sd` with the arguments `args`, Mojo's `S(args)`,
through the callee `f`, which holds the turns of the arguments (`calleeTurns`).
With an initializer, its `self` is a new blank value (`blank`), passed
before the arguments, which `prepare` evaluates and `load` reads; `call`
runs it. The value then moves out of `self`, so that memory it owns is in one
place (#1903). A struct with none is built field by field from the arguments,
each field then moved into place (`fieldsMoved`). A tuple takes a variable at
its last use as a literal of a list does (`literalValue`). The places `pre` die
(`dropPre`) once the arguments are read, and `fin` and `raised` finish the
call as it returns or raises (`callEnds`). A `discard`ed result is not read
back. -/
def constructWith (prog : Program) (fuel : Nat) (ev : Evaluators) (f : Name) (sd : StructDecl)
    (args : List Expr) (blank : EvalM Value) (dropPre : EvalM Unit)
    (prepare : List Param → List Expr → EvalM (List Pending)) (load : List Pending → EvalM (List Arg))
    (call : FunDecl → List Arg → (Result → List Arg → EvalM Unit) → (List Arg → EvalM Unit) → EvalM Result)
    (operand : Expr → EvalM Operand) (loadOperand : Operand → EvalM Value) (destroy : Value → EvalM Unit)
    (getter : GetterCall) (fin : Nat → List Pending → EvalM Value → List Arg → EvalM Unit)
    (raised : Nat → List Pending → List Arg → EvalM Unit) (discard : Bool) : EvalM Result :=
  match sd.init with
  | some fd => do
    let self ← alloc (← blank)
    let ps ← prepare fd.params.tail args
    let as := .place self :: (← load ps)
    dropPre
    let _ ← callTurned call f 1 (initReturns fd) as (fun _ => fin 1 ps (take self)) (raised 1 ps)
    pure (.value (← if discard then pure .none else take self))
  | none => do
    let load t o := do
      let v ← loadOperand o
      if isTupleName sd.name && o matches .moved _ true then moved prog fuel ev (some t) v else pure v
    let operand e := if isOptionalName sd.name then Operand.held <$> operand e else operand e
    let v ← fieldwiseValue prog sd operand load destroy args getter (calleeTurns f).1
    let moves := fieldsMoved prog fuel ev sd v
    dropPre
    fin 0 [] moves []
    pure (.value (← if discard then pure v else moves))

/-- What `return e` gives in a value-returning function: the value of an
owned variable `x` moves out of it, that of a borrowed one is copied, and
any other value, which `value` evaluates, moves from where it was taken
(`movedFrom`). -/
def returnedValue (prog : Program) (fuel : Nat) (ev : Evaluators) (env : Env) (e : Expr)
    (value : EvalM Value) : EvalM Result :=
  match e with
  | .place (.var x) => do
    let some b := env.lookup x | stuck s!"unknown variable {x}"
    pure (.value (← if b.owned then do moved prog fuel ev (some b.ty) (← take b.ref) else do copied prog fuel ev (← readRef b.ref)))
  | e => do pure (.value (← movedFrom prog fuel ev env e (← value)))

/-- Calls the method `m` on the place `p` with `args`: a built-in one, one
of a list, a sequence or a pointer, the comparison of a struct's fields, or the
struct's method. `ends` releases what the call made, when it returns and when
it raises (`callEnds`), and `dropPre` the places that die before the call. -/
def methodCallWith (prog : Program) (env : Env) (fuel : Nat) (ev : Evaluators)
    (ends : (Nat → List Pending → EvalM Value → List Arg → EvalM Unit) ×
      (Nat → List Pending → List Arg → EvalM Unit)) (dropPre : EvalM Unit)
    (p : Place) (m : Name) (args : List Expr) : EvalM Result := do
  let (fin, raised) := ends
  let load := fun ps es => ev.args ps es >>= ev.loadArgs
  if let some v ← builtinMethod prog env ev.placeRef load (listFrom prog fuel ev) p m args then
    dropPre
    fin 0 [] (pure v) []
    return .value v
  let r ← ev.placeRef p
  if m == "$takeFirst" && p matches .transferred _ then
    let v ← take r
    dropPre
    fin 0 [] (pure v) []
    return .value v
  if m == "$move_at" || m == "$swap_at" then
    let ks ← args.mapM fun e => do asInt (← ev.expr e)
    let (r, first) := match ← readRef r (elements := false) with
      | .view o start _ => (o, start)
      | _ => (r, 0)
    let es := ks.map fun k => { r with path := r.path ++ [.elem (first + k.toNat)] }
    match es with
    | [x] => writeRef x (← movedElement prog fuel ev (placeTy prog env p) (← readRef x))
    | [x, y] => do
      let v ← readRef x
      writeRef x (← readRef y)
      writeRef y v
    | _ => stuck "an exchange of elements without its places"
    dropPre
    fin 0 [] (pure .none) []
    return .value .none
  let give (res : Result) : EvalM Result := do
    dropPre
    fin 0 [] (pure res.owned) []
    pure res
  if m == pointerMaker then
    noteReachable r.loc
    return ← give (.value (.pointer (.place r)))
  if let some made := ← shownPointer (placeTy prog env p) m r then return ← give (.value made)
  if ["unsafe_ptr", "unsafe_ptr_mut", "as_c_string_span"].contains m then
    match ← readRef r (elements := false) with
    | .list .. | .string _ => return ← give (.value (.pointer (.place { r with path := r.path ++ [.elem 0] })))
    | .view o start _ => return ← give (.value (.pointer (.place { o with path := o.path ++ [.elem start] })))
    | _ => pure ()
  if seqMethodCall prog env p m && !(placeTy prog env p).any holdsCompared then do
    return ← give (← seqMethodValue r ev.placeRef ev.expr m args)
  if m == viewHeld || m == heldShown then
    let v ← readRef r
    return ← give (← if m == viewHeld then pure (.value v) else do pure (.ref (← alloc v)))
  let t := placeTy prog env p
  let move := if ownsInits prog false then some (movedElement prog fuel ev t) else none
  if m == unsetResize then
    resizeUnset prog fuel ev.destroy move t r (load [⟨.read, "", .int⟩] args <* dropPre)
    fin 0 [] (pure .none) []
    return .value .none
  let equal := elementsEqual prog (ev.call · · (fun _ _ => pure ()) fun _ => pure ()) fuel
  match ← readRef r (elements := false) with
  | .list .. | .listIter .. | .view .. =>
    listCall equal t ev.operand (loadResult ev.load ev.getter) ev.destroy
      (copied prog fuel ev) move dropPre (fin 0 [] · []) fuel r m args
  | .pointer target => do
    let t := placeTy prog env p
    let held := t.bind fun | .listIter u _ => some u | _ => none
    give (← pointerCall t target m args load
      { destroy := ev.destroy, move := moved prog fuel ev held, blank := fun t => blankOf prog fuel t })
  | .struct s _ => do
    if m == fieldEquality then
      compareFields prog (equal true) r (sideOf ev.placeRef ev.expr) args dropPre (fin 0 [] · [])
    else
    let some fd := (findStruct prog s).bind (findMethod · m) | unsetMethod s m
    let some (self, ps) := methodParams fd args | stuck "a method with no self"
    let rest ← ev.args (if s.startsWith typeMark then ps.map standing else ps) args
    let args ← ev.loadArgs (receiverPending prog fd self p r :: rest)
    dropPre
    ev.call fd args (fun r as => fin 1 rest (pure r.owned) as) (raised 1 rest)
  | .string s => do
    -- The methods of a view of a text that are no operations on the text.
    unless ["copy", "__iter__", "$reading", "$moveIterator"].contains m do
      stuck s!"unknown method {m} of a view of a text"
    dropPre
    fin 0 [] (pure .none) []
    pure (.ref (← alloc (.string s)))
  | _ => stuck "a method call on a value that is not a struct"

end MojoGrimoire.Interp
