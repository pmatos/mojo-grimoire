import MojoGrimoire.Core.Moves
import MojoGrimoire.Core.ViewedLiterals
import MojoGrimoire.Interp.Operators
import MojoGrimoire.Check.LoadOrder
import MojoGrimoire.Check.Places

/-!
The arguments and operands of the evaluator (`MojoGrimoire.Interp.Eval`):
what a call receives, an element of an `Int` passed `mut` receiving a
temporary together with the `Int` it is written back into (#222); what
evaluation finds of an operand before it
reads it once every operand of its operation is evaluated, the order in
which an operation reads its operands and a call reads its arguments,
and the binding of a function's parameters to its arguments.

An operand that is a place passed by value, or a call that returns a
reference, is only located when it is evaluated: as in Mojo, it is read
once every operand has been evaluated, so a call among the later operands
may change it first. A literal is built, and a transfer moves, only once
every operand of its operation is evaluated (#282, #315). A subscript
`p[i]` of a struct that declares `__getitem__` and `__setitem__`, which
inference makes a call of the getter (#191), is an operand of its own
kind: Mojo locates its receiver and evaluates its index in order, but
calls the getter only when it reads the operand
(`MojoGrimoire.Check.lateGetter`), before it reads the operation's other
operands. It copies the arguments of `var` parameters in the same pass
(`loadFirst`). The operand of a unary operator, and those of `and` and
`or`, are read at once. A value used by value (`byValueIn`), such as an
`Int`, a `Bool` or a `TrivialRegisterPassable` struct, passed to a `read`
parameter is passed by value: Mojo copies it.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- An argument as a call receives it: a place, passed by reference, or a
value, passed by moving or copying it. `temp` is a value passed to a
borrowing parameter in its own slot, which the caller destroys after the call.
`tempWith r back made` is the temporary in the slot `r` of a subscript read
late passed `mut`, an element of an `Int` among them (#222, #1582), whose
value `back` stores once the call returns, and whose index holds the
temporaries `made`, which `back` destroys. -/
inductive Arg where
  | place (r : Ref)
  | value (v : Value)
  | temp (r : Ref)
  | tempWith (r : Ref) (back : EvalM Unit) (made : List Ref)

mutual
/-- An operand as evaluation first finds it: a place passed by value, or
the reference that a call returns, located but not yet read; the value of
any other expression; a subscript of a struct, `getter fd args pre early
post`, whose getter `fd` is called with the arguments `args` when the
operand is read, destroying the values in `pre` once they are read, and
those in `early` then `post` once it is done, before and after the
temporaries it borrows (`Core.Expr.withDrops`); an element of an `Int`,
`intElem base i pre early post`, whose base `base` is located, or read late
itself when it is an element of an `Int` too, and whose
index `i` is evaluated, but which reads its index and its element only
when the operand is read, as a subscript read late does, destroying the
values in `pre` once the index is read and those in `early` then `post`
once the element is; a literal `literal os`,
whose elements `os` are evaluated but which is built only when the
operand is read; a place that a transfer moves, `moved r named`, `named`
when `r` is a variable or field moved at its last use; a field that moves into
a temporary first, `apart r ty` with its type (`Core.movedApart`); or a place, `last r drops`, whose copy is the last use of `drops`, which die right
after it (`Core.dyingAfter`). -/
inductive Operand where
  | loc (r : Ref)
  | val (v : Value)
  | getter (fd : FunDecl) (args : List Pending) (pre early post : List Place)
  | intElem (base : Operand) (index : Operand) (pre early post : List Place)
  | literal (os : List Operand) (ty : Option Ty) (drops : List Place)
  | moved (r : Ref) (named : Bool)
  | last (r : Ref) (drops : List Place)
  | apart (r : Ref) (ty : Option Ty)

/-- An argument before the operands passed by value are read: `load o` is
read into a value when the call is made, `copy o` too, for a `var`
parameter, and `temp o` into a temporary passed to a borrowing
parameter. For a borrowed scalar literal, `literal o name` copies the
loaded operand into its named slot or a call-owned temporary. `mutLate o
set` is a subscript read late passed `mut`, read into a temporary that the
setter `set` stores back, or, with no setter, the reference that its getter
returns (#1582). -/
inductive Pending where
  | arg (a : Arg)
  | load (o : Operand)
  | copy (o : Operand)
  | temp (o : Operand) (first : Bool := false)
  | literal (o : Operand) (name : Option Name) (first : Bool := false)
  | move (p : Place)
  | mutLate (o : Operand) (set : Option FunDecl)

end

mutual
/-- The operand `o` read with none of the drops of its subscripts read late
and its literals, at any depth, and none of the temporaries of their
arguments destroyed: read first of the two reads of the index of a
subscript read late passed `mut`, whose second read destroys them
(#1582). -/
def Operand.undropped : Operand → Operand
  | .getter fd args _ _ _ => .getter fd (Pending.undroppedAll args) [] [] []
  | .intElem base i _ _ _ => .intElem base.undropped i.undropped [] [] []
  | .literal os t _ => .literal (Operand.undroppedAll os) t []
  | .last r _ => .loc r
  | o => o

/-- The operands `os`, each `Operand.undropped`. -/
def Operand.undroppedAll : List Operand → List Operand
  | [] => []
  | o :: os => o.undropped :: Operand.undroppedAll os

/-- The pending argument `p` with its operand `Operand.undropped`, and a
temporary passed as a place, which the second read destroys. -/
def Pending.undropped : Pending → Pending
  | .arg (.temp r) => .arg (.place r)
  | .load o => .load o.undropped
  | .copy o => .copy o.undropped
  | .temp o r => .temp o.undropped r
  | .literal o x r => .literal o.undropped x r
  | .mutLate o set => .mutLate o.undropped set
  | p => p

/-- The pending arguments `ps`, each `Pending.undropped`. -/
def Pending.undroppedAll : List Pending → List Pending
  | [] => []
  | p :: ps => p.undropped :: Pending.undroppedAll ps
end

mutual
/-- The temporaries that the arguments of the subscripts read late in the
operand `o` hold, at any depth, in the order they were made. -/
def Operand.temps : Operand → List Ref
  | .getter _ args _ _ _ => Pending.tempsAll args
  | .intElem base i _ _ _ => base.temps ++ i.temps
  | _ => []

/-- The temporaries that the pending arguments `ps` hold (`Operand.temps`). -/
def Pending.tempsAll : List Pending → List Ref
  | [] => []
  | .arg (.temp r) :: ps => r :: Pending.tempsAll ps
  | .load o :: ps | .copy o :: ps | .temp o _ :: ps | .literal o _ _ :: ps | .mutLate o _ :: ps =>
    o.temps ++ Pending.tempsAll ps
  | _ :: ps => Pending.tempsAll ps
end

/-- The operand retained from evaluating an expression. A returned
reference is located now and may be read later. -/
def Operand.ofResult : Result → Operand
  | .ref r => .loc r
  | .value v => .val v

/-- The parameter `p` of a function that is called through a value. Like one that stands for `*xs`
(`standsForPack`), a `var` parameter takes a variable given at its last use by a move into a place that
the call makes, which runs its move initializer. An argument that `**k` takes has no such place, nor
has one of a function that a function type bounds (`directMark`). -/
def standing (p : Param) : Param := if p.name.contains '=' || p.name.endsWith directMark then p else { p with name := p.name ++ "*" }

/-- When the element `o` of a literal is read once the literal is built:
the elements in source order, `2`, as `Operand.rank` ranks a plain
operand, a variable moved at its last use among them, and a place that a
transfer `p^` moves last, `3`, so that a nested literal is built before its
later sibling moves a place (#308). -/
def Operand.literalRank : Operand → Nat
  | .moved _ false => 3
  | _ => 2

/-- When the operand `o` is read among its operation's: a subscript read
late, an element of an `Int` and a literal, `1`, before any other, `2`, and
a place that a transfer moves, `3`, after every literal and place is read.
Literals are built and getters called in operand order (#782, #1582). -/
def Operand.rank : Operand → Nat
  | .getter .. | .intElem .. | .literal .. => 1
  | .moved .. => 3
  | _ => 2

/-- When the operand `o`, whose value is copied into a `var` parameter or a
field of `MojoGrimoire.Check.copiedField`, is read: a place is copied as a subscript read late is
called, `1`, in operand order (#1148), and any other as `Operand.rank`
says. -/
def Operand.copyRank : Operand → Nat
  | .loc _ | .last .. | .apart .. => 1
  | o => o.rank

/-- When the pending argument `p` is read among its call's: first a subscript read late passed `ref`,
which needs a temporary, `0` (#1582), then a copy into a
`var` parameter, a subscript read late and a literal, `1`, in operand
order, then any other, a subscript read late passed `mut` among them, and
last a transfer, which moves once every argument is read. What moves into a
parameter in its turn (`Operand.apart`) does so among the copies. -/
def Pending.rank : Pending → Nat
  | .copy o => o.copyRank
  | .temp _ true | .literal _ _ true => 0
  | .load o | .temp o _ | .literal o _ _ => o.rank
  | .arg _ | .mutLate .. => 2
  | .move _ => 3

/-- When the operand `o` of the field of type `t` of a `@fieldwise_init`
construction of the struct `s` is read: like an argument, which the field
copies if `MojoGrimoire.Check.copiedField` holds. In a tuple, a variable moved
at its last use is read in its turn among the copies. -/
def fieldRank (prog : Program) (trivial : Thunk (List Name)) (s : Name) (o : Operand) (t : Ty) : Nat :=
  if isTupleName s && o matches .moved _ true then 1 else
  if copiedField prog trivial t then o.copyRank else o.rank

/-- Reads `xs` with `load`, by `rank`, each rank in order: Mojo calls the
getters of the subscripts read late, builds literals and copies into `var`
parameters (#191, #782, #1148), reads the other operands, and then moves the
places that transfers take, once every argument is read. Operands that have
`turns` (`operandTurns`) are read by them in each rank. `stage` calls the getter of
an operand of the first rank whose reading waits for the second, in its turn
among the other operands (#1550): what it gives is read then. -/
def loadFirst {α β : Type} (rank : α → Nat) (load : α → EvalM β) (xs : List α)
    (turns : List Nat := []) (stage : α → EvalM (Option α) := fun _ => pure none) :
    EvalM (List β) := do
  if xs.all (rank · == 2) then return ← xs.mapM load
  let order := inTurn turns xs.zipIdx
  let mut out : Array (Option β) := xs.toArray.map fun _ => none
  let mut staged : Array (Option α) := xs.toArray.map fun _ => none
  for r in [0, 1, 2, 3] do
    for (x, i) in order do
      if rank x == r then
        if r == 1 then
          match ← stage x with
          | some y => staged := staged.set! i (some y)
          | none => out := out.set! i (some (← load x))
        else out := out.set! i (some (← load x))
      else if r == 2 then
        if let some (some y) := staged[i]? then out := out.set! i (some (← load y))
  pure (out.toList.filterMap id)

/-- A call of the getter of a subscript read late, with its arguments and its
drops (`Operand.getter`). -/
abbrev GetterCall := FunDecl → List Pending → List Place → List Place → List Place → EvalM Result

/-- The operand `o` staged in the first round of its operation's reads
(`loadFirst`): a subscript read late calls its getter with `call`, and what
the getter returns is read in the second round. -/
def stageWith (call : GetterCall) : Operand → EvalM (Option Operand)
  | .getter fd args pre early post => do pure (some (.ofResult (← call fd args pre early post)))
  | _ => pure none

/-- The values of the two operands of an operator, read as `loadFirst`
reads them, with `call` calling the getter of a subscript read late, which
leaves what it returns to be read with the plain operands (#1550), except
that a literal on the left, `lit`, is built once the getter of a subscript
on the right has been called, or the element of an `Int` on the right read,
a literal of one `Int` too, whose operand is its element's. -/
def loadPair (call : GetterCall) (load : Operand → EvalM Value) (lit : Bool) (x y : Operand) :
    EvalM (Value × Value) := do
  let stage := stageWith call
  if (lit || x matches .literal ..) && (y matches .getter .. | .intElem ..) then
    let y ← if y matches .intElem .. then .val <$> load y else pure ((← stage y).getD y)
    pure (← load x, ← load y)
  else
    let [v, w] ← loadFirst Operand.rank load [x, y] (stage := stage) | stuck "two operands"
    pure (v, w)

/-- The values of the elements `os` of a literal once it is built, each
read by `load`, in source order but for a transfer (`literalRank`). -/
def literalValues (load : Operand → EvalM Value) (os : List Operand) : EvalM (List Value) :=
  loadFirst Operand.literalRank load os

/-- The value of a literal once it is built: its elements' values
(`literalValues`), each moved into the list by `move` once all are read,
and a variable moved at its last use moved once before, as it is read. -/
def literalValue (move : Value → EvalM Value) (load : Operand → EvalM Value) (os : List Operand) :
    EvalM Value := do
  let vs ← literalValues (fun o => do
    let v ← load o
    if o matches .moved _ true then move v else pure v) os
  pure (.packed (← vs.mapM fun v => move v.narrow))

/-- The operand of the hidden list of an optional value: a variable at its last
use moves into it once, as into a `var` parameter. -/
def Operand.held : Operand → Operand
  | .literal os t drops => .literal (os.map fun | .moved r _ => .moved r false | o => o) t drops
  | o => o

/-- The getter, its arguments and its drops, of the operand `e` when it is
a subscript read late (`MojoGrimoire.Check.lateGetter`), wrapped or not
with the hidden variable that its getter fills. -/
def lateCall (prog : Program) :
    Expr → Option (Name × List Expr × List Place × List Place × List Place)
  | .call f args => if lateGetter prog f then some (f, args, [], [], []) else none
  | .withDrops (.call f args) pre early post =>
    if lateGetter prog f then some (f, args, pre, early, post) else none
  | .temp _ e => lateCall prog e
  | _ => none

/-- The setter that stores back the temporary of the subscript read late
whose getter is `f`, passed `mut` (`Pending.mutLate`, #1582): none when the
getter returns a reference through a `mut` or `ref` `self`, which may change
and is passed as it is. -/
def lateSetter (prog : Program) (f : Name) : Option FunDecl := do
  if refElement prog f then none
  findCallee prog (← pairedMethod prog setterFor f)

/-- The base, the index and the drops of the operand `e` when it is an
element of an `Int`, `q[i]`, that elaboration marks as read late, with what
dies once it is read and with the hidden variable that it fills: an operand
read late, as a subscript of a struct with a setter is (`Operand.intElem`,
`MojoGrimoire.Elab.markLate`, #1582). An element that is not marked is read
where it stands. -/
def lateElem (prog : Program) (env : Env) :
    Expr → Option (Place × Expr × List Place × List Place × List Place)
  | .withDrops (.place (.index q i)) pre early post =>
    if (placeTy prog env q).any (·.isNum) then some (q, i, pre, early, post) else none
  | .temp _ e => lateElem prog env e
  | _ => none

/-- Whether the operand `e` is read late: a subscript whose getter is called
then (`lateCall`), an element of an `Int` (`lateElem`), a part copied
right before the variable that holds it dies (`Core.dyingAfter`), or a field
that moves into a temporary (`Core.movedApart`). -/
def lateOperand (prog : Program) (env : Env) (e : Expr) : Bool :=
  e.dyingAfter?.isSome || e.movedApart?.isSome || (lateCall prog e).isSome || (lateElem prog env e).isSome

/-- The located operand `o`, whose copy is the last use of `drops`
(`Core.dyingAfter`): they die once it is copied, or now for a value. -/
def lastCopy (drop : List Place → EvalM Unit) (drops : List Place) : Operand → EvalM Operand
  | .loc r => pure (.last r drops)
  | o => do drop drops; pure o

/-- The hidden variable that elaboration gives a subscript read late, or an
element of an `Int`, as a temporary origin argument
(`MojoGrimoire.Elab.isTempArg`), and the operand that fills it when it is
read: `Expr.temp x e` where `e` is read late (#378), or is a literal, made then. -/
def lateTemp (prog : Program) (env : Env) : Expr → Option (Name × Expr)
  | .temp _ (.list .int [_]) => none
  | .temp x e@(.list ..) | .temp x e@(.withDrops (.list ..) ..) => some (x, e)
  | .temp x e => if lateOperand prog env e then some (x, e) else none
  | _ => none

/-- The reference that the parameter `prm` is bound to, given the argument at
`r`: a list made for a parameter that takes a view is shown whole
(`Param.viewsLiteral`). -/
def shownWhole (prm : Param) (r : Ref) : EvalM Ref := do
  unless prm.ty matches .listIter _ (.view _) do return r
  let .list es _ ← readRef r (elements := false) | return r
  allocAs prm.ty (.view r 0 es.length)

/-- The variables a function starts with: its parameters bound to the
arguments, each owned when it is passed `var`, even in place (#888). The temporaries are given
locations of their own. The result of an `out` parameter is a value of its
own type that the function leaves in a fresh cell, which the call reads
once the body returns. -/
def bindParams (prog : Program) (fuel : Nat) : List Param → List Arg → EvalM Env
  | prm :: prms, args => do
    if prm.conv == .out && prm.name != "self" then
      let cell ← allocAs prm.ty (← blankOf prog fuel prm.ty)
      let rest ← bindParams prog fuel prms args
      pure ((prm.name, ⟨cell, false, prm.ty, false, prm.conv⟩) :: rest)
    else match args with
      | [] => pure []
      | a :: rest => do
        let bound ← bindParams prog fuel prms rest
        let b ← match a with
          | .place r => do
            unless prm.conv == .out do discard (readRef r (elements := false))
            pure ⟨← shownWhole prm r, prm.conv == .owned, prm.ty, false, prm.conv⟩
          | .value v => do pure ⟨← allocAs prm.ty v.narrow, prm.conv == .owned, prm.ty, false, prm.conv⟩
          | .temp r | .tempWith r _ _ => do
            noteArray r.loc prm.ty
            pure ⟨← shownWhole prm r, false, prm.ty, false, prm.conv⟩
        pure ((prm.name, b) :: bound)
  | [], _ => pure []


/-- The operand `o` of a literal that initializes a value where it stands
(`standing`, #1397): a literal there is built at once, by `load`, and so
is an element of an `Int` read, and any other operand is left as it is. -/
def standingOperand (standing : Bool) (load : Operand → EvalM Value) (o : Operand) :
    EvalM Operand :=
  match o with
  | .literal .. | .loc _ | .intElem .. => if standing then do pure (.val (← load o)) else pure o
  | o => pure o

/-- The operand of the argument `e` of a call, given the arguments `rest`
after it. In a subscript assignment, `setter`, a literal assigned, the last
argument, is built by `eval` as it is evaluated, as a declared one is,
before the call reads anything in the index (#1421). -/
def assignedOperand (setter : Bool) (rest : List Expr) (eval : Expr → EvalM Value)
    (operand : Expr → EvalM Operand) (e : Expr) : EvalM Operand :=
  if setter && rest.isEmpty && standingLiteral e then .val <$> eval e else operand e
