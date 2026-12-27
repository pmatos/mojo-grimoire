import MojoGrimoire.Check.Change
import MojoGrimoire.Check.LoadOrder
import MojoGrimoire.Check.Pass
import MojoGrimoire.Check.PointerCalls

/-!
The references that the late getters of an operation invalidate once all
its operands are evaluated.

A late getter whose `__getitem__` takes a place `mut` changes it when it is
called, whatever its body does. It is called when the operation loads its
operands, or, when it is stored back, passed `mut`, when the operation
reads them, in operand order (`LoadOrder`). Every operand was located
before, so the change invalidates each reference into an element of a list
that the place holds among the operands still in use then. The use of an
operand ends when it is copied, when it is read by value, or once the
operation is done. A literal operand is built in its turn, from its
elements in their order: a late getter among them is called, a literal
built, and any other element copied. A literal converted to an `Int` is
built as a call of its elements, which reads them once all its getters are
called. The getter in the index of an element of an `Int` read late is
called when the element is loaded. An argument that a late getter, or the
setter of `s[I] = V`, takes `ref` as its index is evaluated in its turn, with the late getters in it,
which make their changes then, as a nested call does (`withTurn`,
`turnLiteral`).

The changes of a late getter that is an operand of an operation wait for
that operation (`deferred`): the operation checks its steps
(`settleSteps`), then makes every change deferred since its operands
started (`claimSlots`), so that a reference located after the operation,
by an enclosing one, is not invalidated, and one located before is.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the argument `a` of `callee`, for its parameter `prm`, is
evaluated in its turn into a value of its own (`argTurn`): a literal or a
late getter built then, or a call that returns a value, whose references
and changes are then its own, not those of the call. A place passed so,
a late getter that returns a reference, or a call that returns one
(`returnsRef`), stays a reference until the call. -/
def argInTurn (prog : Program) (callee : Option Name) (prm : Option Param) (a : Expr) :
    CheckM Bool := do
  let some f := callee | return false
  match argTurn prog f prm a with
  | .built => pure true
  | .evaluated => pure !(← returnsRef prog (argCore a))
  | .late | .located | .referenced => pure false

/-- The arguments `args` of `callee`, for the parameters `prms`, as the
call reads them once they are evaluated: one built in its turn
(`argInTurn`) is read no more, and stands as `0`, which reads and changes
nothing: the call's load order and the marks of its arguments go by
position. -/
def loadedArgs (prog : Program) (callee : Name) : List Param → List Expr → CheckM (List Expr)
  | prms@(_ :: ps), a :: args => do
    unless lateGetter prog callee || setterCallee callee do return a :: args
    let rest ← loadedArgs prog callee ps args
    pure ((if ← argInTurn prog (some callee) prms.head? a then .int 0 else a) :: rest)
  | _, args => pure args

mutual
/-- The places that the late getters of the operand `e` change once they
are called: those that a late getter takes `mut`, with those of the late
getters among its arguments, which it calls first, and those of the late
getters among the elements of a literal, but those of an argument
evaluated in its turn (`argTurn`). -/
def slotChanges (prog : Program) : Expr → CheckM (List Place)
  | .withDrops e _ _ _ | .temp _ e => slotChanges prog e
  | .call f args => do
    unless lateGetter prog f do return []
    let .ok sig := callSig prog f | return []
    pure ((← changedArgs prog sig.params args) ++ (← reachedArgs prog sig.params args) ++
      (← slotChangesArgs prog (some f) sig.params args))
  | .list _ es => slotChangesArgs prog none [] es
  | _ => pure []

/-- The places that the late getters of the arguments `es` of `callee`,
or of the elements `es` of a literal, for the parameters `prms` change
(`slotChanges`). -/
def slotChangesArgs (prog : Program) (callee : Option Name) :
    List Param → List Expr → CheckM (List Place)
  | _, [] => pure []
  | prms, e :: es => do
    let rest ← slotChangesArgs prog callee prms.tail es
    if callee.any (argTurn prog · prms.head? e != .late) then pure rest
    else pure ((← slotChanges prog e) ++ rest)
end

mutual
/-- The places that the arguments of the late getters in the operand `e` move once these are called, as
`slotChanges` finds what they change. The arguments of one that may raise move as they are evaluated. -/
def slotMoves (prog : Program) : Expr → List Place
  | .withDrops e _ _ _ | .temp _ e => slotMoves prog e
  | .call f args => match lateGetter prog f, callSig prog f with
    | true, .ok sig => (if (findCallee prog f).any (·.raises) then [] else takenArgs sig.params args) ++ slotMovesArgs prog (some f) sig.params args
    | _, _ => []
  | .list _ es => slotMovesArgs prog none [] es
  | _ => []

/-- `slotMoves` for the arguments `es` of `callee`, or for the elements `es` of a literal. -/
def slotMovesArgs (prog : Program) (callee : Option Name) : List Param → List Expr → List Place
  | _, [] => []
  | prms, e :: es => (if callee.any (argTurn prog · prms.head? e != .late) then [] else slotMoves prog e) ++
    slotMovesArgs prog callee prms.tail es
end

/-- The places that the arguments `args` of the late getter `f`, for the
parameters `prms`, read when it is called, `locs` for each
(`getterArgLocs`), with those of an argument stored back once the call is
done (`loadsBack`) second, as its getters read them again then, and the
places that the late getters among them change (`slotChanges`), but
those of an argument evaluated in its turn (`argTurn`). -/
def getterArgParts (prog : Program) (f : Name) :
    List Param → List Expr → List (List Place) → CheckM (List Place × List Place × List Place)
  | prms, a :: args, ps :: locs => do
    let (own, back, ch) ← getterArgParts prog f prms.tail args locs
    let ch ← if argTurn prog f prms.head? a == .late then do pure ((← slotChanges prog a) ++ ch)
      else pure ch
    pure (if loadsBack prog prms.head? a then (own, ps ++ back, ch) else (ps ++ own, back, ch))
  | _, _, _ => pure ([], [], [])

/-- The places that the late getter `e` reads when it is called, those
that it reads again once it is done second, and the places that it
changes, those of its late getters included (`getterArgParts`). -/
def getterParts (prog : Program) (e : Expr) : CheckM (List Place × List Place × List Place) :=
  match argCore e with
  | .call f args => do
    unless lateGetter prog f do return (← lateLocs prog e, [], [])
    let .ok sig := callSig prog f | return (← lateLocs prog e, [], [])
    let (own, back, ch) ← getterArgParts prog f sig.params args
      (← getterArgLocs prog f sig.params args)
    pure (own, back, (← changedArgs prog sig.params args) ++ (← reachedArgs prog sig.params args) ++ ch)
  | _ => do pure (← lateLocs prog e, [], [])

/-- The index of `e`, an element of an `Int` read late whose index is the
call of a late getter, which is called when the element is loaded. -/
def intIndexGetter? (prog : Program) : Expr → CheckM (Option Expr)
  | .place (.index q i) | .withDrops (.place (.index q i)) _ _ _ => do
    unless getterCall prog i do return none
    let t ← tryCatch (placeTy prog q) fun _ => pure .unknown
    pure (if t.isNum then some i else none)
  | _ => pure none

/-- Whether the late getter in the index of the place `p`, passed to `prm`, waits for the call: `p` is an
element of an `Int` passed `mut`, which is read once the arguments before it are (#1582). -/
def lateLane (prog : Program) (prm : Param) (p : Place) : CheckM Bool := do
  unless prm.conv == .mutable do return false
  pure (← intIndexGetter? prog (.place p)).isSome

/-- An event of the steps of an operation: the use of the references of
the group `g` ends, or a late getter changes and moves places while the
references of its own index, the group `own`, are in use. -/
inductive SlotEvent where
  | ends (g : Nat)
  | change (ps : Waiting) (own : Nat)

/-- The references that an operation's operands located, in the order
they were located, each with the number of its group, and the number of
groups so far. -/
structure SlotPlan where
  next : Nat := 0
  refs : Array (Nat × Place) := #[]

/-- Adds the group of the references `ps`, and gives its number. -/
def SlotPlan.group (pl : SlotPlan) (ps : List Place) : SlotPlan × Nat :=
  ({ next := pl.next + 1, refs := pl.refs ++ ps.toArray.map (pl.next, ·) }, pl.next)

/-- The events of the late getter `e`: it reads its index, which a getter
`stored` back reads again once the operation is done, and then changes
what it takes `mut`, while the index of an argument stored back, which it
reads again then, is still in use (`getterParts`), and all it reads when
it is called `again` once the operation is done, as the index of an
element of an `Int` stored back is. -/
def getterEvents (prog : Program) (pl : SlotPlan) (e : Expr) (stored : Bool)
    (again := false) : CheckM (SlotPlan × List SlotEvent) := do
  let (own, back, changes) ← getterParts prog e
  let (own, back) := if again then ([], own ++ back) else (own, back)
  let (pl, g) := pl.group own
  let (pl, _) := pl.group back
  let ch := SlotEvent.change ⟨changes, slotMoves prog e⟩ g
  pure (pl, if stored then [ch] else [.ends g, ch])

/-- The place that the operand `e` moves, if it is a transfer: it is read last. -/
def movedOperand : Expr → List Place
  | .transfer q | .temp _ (.transfer q) => [q]
  | _ => []

/-- The events of the element `e` of a literal that is neither a literal
nor a literal of one `Int`: a late getter is called, and any other element
copied then, or, in a literal `converted` to an `Int`, read once all its
getters are called; gives the events and the groups read so. A late
getter that returns a reference (`refGetter`) is called then, but its
reference is read only once the literal is built, so what its index reads
is in use until then. -/
def leafEvents (prog : Program) (converted : Bool) (pl : SlotPlan) (e : Expr) :
    CheckM (SlotPlan × List SlotEvent × List Nat) := do
  if refGetter prog e then
    let g := pl.next
    let (pl, ev) ← getterEvents prog pl e true
    pure (pl, ev, [g])
  else if getterCall prog e then
    let (pl, ev) ← getterEvents prog pl e false
    pure (pl, ev, [])
  else
    let (pl, g) := pl.group (movedOperand e ++ (← nestedLocs prog e))
    pure (if converted then (pl, [], [g]) else (pl, [.ends g], []))

mutual
/-- The events of building a literal of the elements `es` in its turn,
from its elements in their order, with the groups that a literal
`converted` to an `Int` reads once all its getters are called. -/
def literalEvents (prog : Program) (converted : Bool) (pl : SlotPlan) :
    List Expr → CheckM (SlotPlan × List SlotEvent × List Nat)
  | [] => pure (pl, [], [])
  | e :: es => do
    let (pl, ev, read) ← elementEvents prog converted pl e
    let (pl, ev', read') ← literalEvents prog converted pl es
    pure (pl, ev ++ ev', read ++ read')

/-- The events of the element `e` of a literal (`literalEvents`). A
literal `[x]` of one `Int` is read as `x` is (`intSingle?`). A literal
among the elements of one that is not `converted` is built in its turn,
when it reads what it reads once built. -/
def elementEvents (prog : Program) (converted : Bool) (pl : SlotPlan) (e : Expr) :
    CheckM (SlotPlan × List SlotEvent × List Nat) :=
  match intSingle? e with
  | some x => leafEvents prog converted pl x
  | none => match e with
    | .list _ es | .withDrops (.list _ es) _ _ _ => do
      let (pl, ev, read) ← literalEvents prog converted pl es
      pure (if converted then (pl, ev, read) else (pl, ev ++ read.map .ends, []))
    | e => leafEvents prog converted pl e
end

/-- The step of the operand `e` at the index `i` of an operation of order
`order`, and its events there. A late getter is called in its rank's step,
or in the step that reads the operands when it is stored back
(`loadsBack`); a literal is built in its turn, as a call of its elements
when its parameter is an `Int`; the getter in the index of an element of
an `Int` is called when the element is loaded, and, passed `mut`, called
again when it is stored back, also where no drops wrap it, which
`loadsBack` cannot tell from a subscript of a list; a literal of one
`Int` that is no getter, passed to a call, is built with the call's
literals, in the rank of copies, so its use ends then (`intSingle?`);
any other operand stops being in use when it is copied, in the rank of
copies, or when it is read by value. -/
def operandEvents (prog : Program) (order : LoadOrder) (pl : SlotPlan) (i : Nat) (e : Expr) :
    CheckM (SlotPlan × Nat × List SlotEvent) := do
  let prm := order.param i
  let a := (intSingle? e).getD e
  match argCore a with
  | .list _ es => do
    let (pl, ev, read) ← literalEvents prog (prm.any (·.ty == .int)) pl es
    pure (pl, order.step prog i e, ev ++ read.map .ends)
  | _ =>
    if getterCall prog a then
      let stored := loadsBack prog prm a
      let (pl, ev) ← getterEvents prog pl a stored
      pure (pl, if stored then order.stepAt i 2 else order.step prog i e, ev)
    else if let some g ← intIndexGetter? prog a then
      let stored := prm.any (·.conv == .mutable)
      let (pl, ev) ← getterEvents prog pl g stored (again := stored)
      pure (pl, order.stepAt i (if stored then 2 else 1), ev)
    else
      let (pl, g) := pl.group (movedOperand a ++ (← lateLocs prog a))
      let r := if order matches .arguments .. && (intSingle? e).isSome then 1
        else order.rank prog i e
      let byValue := prm.any fun p => p.conv == .read && byValueIn prog p.ty
      pure (pl, order.stepAt i r, if r == 1 || byValue then [.ends g] else [])

/-- Rejects a reference among the operands `es` of an operation of order
`order` that one of its late getters invalidates while it is in use: one
into an element of a list that a place the getter changes holds
(`shapesInvalidated`), or a place that is read after one of them moved it. Nothing is checked when no late getter's change
waits for the operation and no operand is an element read late through a
late getter, a literal that holds one or such an element, or when none of
its late getters changes or moves a place; the shapes of each place are found once. -/
def settleSteps (prog : Program) (order : LoadOrder) (es : List Expr) : CheckM Unit := do
  let s ← get
  unless s.deferred.size > s.slotFrom || es.any fun e => getterOperand prog e ||
      match e with | .place (.index _ i) => getterCall prog i | _ => false do return
  let mut pl : SlotPlan := {}
  let mut ops : Array (Nat × List SlotEvent) := #[]
  for (e, i) in es.zipIdx do
    let (pl', st, ev) ← operandEvents prog order pl i e
    pl := pl'
    ops := ops.push (st, ev)
  let events := order.steps.flatMap fun step => (ops.toList.filter (·.1 == step)).flatMap (·.2)
  unless events.any (fun | .change w _ => !(w.changed.isEmpty && w.moved.isEmpty) | _ => false) do return
  let mut known : List (Place × List Shape) := []
  for p in events.flatMap (fun | .change w _ => w.changed | _ => []) ++ pl.refs.toList.map (·.2) do
    unless (known.lookup p).isSome do known := (p, ← placeShapesOr prog p) :: known
  let shapesOf p := (known.lookup p).getD []
  let refs := pl.refs.toList.map fun (g, p) => (g, p, shapesOf p)
  let mut ended : Array Bool := Array.replicate pl.next false
  for x in events do
    match x with
    | .ends g => ended := ended.set! g true
    | .change w own =>
      for q in w.moved do
        if let some (_, p, _) := refs.find? fun (g, p, _) => g != own && !ended.getD g false && overlaps p q then
          flowThrow (CheckError.uninitializedUse p)
      for q in w.changed do
        let ms := shapesOf q
        for (g, p, os) in refs do
          if g != own && !ended.getD g false && shapesInvalidated ms os then
            flowThrow (CheckError.invalidatedReference p)

/-- Makes every change and move deferred since the operands of the operation being
checked started (`slotFrom`), in order: no two of them move one place. -/
def claimSlots (prog : Program) : CheckM Unit := do
  let s ← get
  let ds := s.deferred.extract s.slotFrom s.deferred.size
  unless ds.isEmpty do
    set { s with deferred := s.deferred.extract 0 s.slotFrom }
    for w in ds do
      for q in w.moved do
        unless initialized (← lookup (splitPlace q).1).uninit (splitPlace q).2 do flowThrow (.uninitializedUse q)
        markMoved prog q
      for q in w.changed do changePlace prog q

/-- Rejects a late getter among the operands checked that raises where nothing may (`owed`). -/
def rejectOwed : CheckM Unit := do
  if (← get).owed then throw .raisingCall

/-- Calls the late getters among the operands `es` of the operation of order
`order`: one may not raise where nothing may (`rejectOwed`). Then checks the steps of the
operation (`settleSteps`), and makes the changes of the getters. -/
def settleOperands (prog : Program) (order : LoadOrder) (es : List Expr) : CheckM Unit := do
  rejectOwed
  settleSteps prog order es
  claimSlots prog

/-- Whether the call of `callee`, `late` or not, waits for the operation that it is an operand of (`slotted`):
that of a late getter, but not in an element of a literal that stands. -/
def waits (prog : Program) (late : Bool) (callee : Name) : CheckM Bool := do
  let s ← get
  pure (late && lateGetter prog callee && s.slotted && !s.standing)

/-- Moves the places `ps`, which the arguments of the call of `callee` take, and gives those that move later,
with a call that waits (`waits`) and cannot raise. -/
def takePlaces (prog : Program) (late : Bool) (callee : Name) (ps : List Place) : CheckM (List Place) := do
  if !(findCallee prog callee).any (·.raises) && (← waits prog late callee) then return ps
  for q in ps do markMoved prog q
  pure []

/-- Records the changes `own` of the call of `callee`, once its operands
`pending`, of order `order`, are taken and its steps checked: a late
getter that waits for an operation (`waits`) defers them to that operation, with the places `taken`
that it moves then, after those that its own late getters deferred; any other call makes them, after those
that its own late getters deferred to it. -/
def recordCall (prog : Program) (late : Bool) (callee : Name) (pending : List Expr)
    (order : LoadOrder) (own : List Place) (taken : List Place := []) : CheckM Unit := do
  let s ← get
  unless lateGetter prog callee && s.slotted do rejectOwed
  settleSteps prog order pending
  if ← waits prog late callee then
    unless own.isEmpty && taken.isEmpty do modify fun s => { s with deferred := s.deferred.push ⟨own, taken⟩ }
  else
    claimSlots prog
    for q in own do changePlace prog q

end MojoGrimoire.Check
