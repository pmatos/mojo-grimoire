import MojoGrimoire.Check.Change
import MojoGrimoire.Check.LoadOrder
import MojoGrimoire.Check.Pass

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

/-- Whether the argument `a` of `callee`, for the first of the parameters
`prms`, is built in its turn (`takenInTurn`) into a value of its own: a
literal, a late getter or a call that returns a value, whose references
and changes are then its own, not those of the call. A place passed so,
or a call that returns a reference (`returnsRef`), stays a reference until
the call. -/
def argInTurn (prog : Program) (callee : Option Name) (prms : List Param) (a : Expr) :
    CheckM Bool := do
  unless callee.any (takenInTurn prog · prms.head?) do return false
  match a with
  | .place _ | .withDrops (.place _) .. => pure false
  | .withDrops e .. => pure (getterCall prog e || !(← returnsRef prog e))
  | e => pure (getterCall prog e || !(← returnsRef prog e))

/-- The arguments `args` of `callee`, for the parameters `prms`, as the
call reads them once they are evaluated: one built in its turn
(`argInTurn`) is read no more, and stands as `0`. -/
def loadedArgs (prog : Program) (callee : Name) : List Param → List Expr → CheckM (List Expr)
  | prms@(_ :: ps), a :: args => do
    let rest ← loadedArgs prog callee ps args
    pure ((if ← argInTurn prog (some callee) prms a then .int 0 else a) :: rest)
  | _, args => pure args

/-- The places that the arguments `es` of the late getter `f`, for the
parameters `prms`, read late, but those of an argument taken in its turn
(`argInTurn`), which it builds before the operands after it are located.
A literal taken otherwise is built when the getter is called, so its
elements are read then (`elemLocs`). -/
def turnLocs (prog : Program) (f : Name) : List Param → List Expr → CheckM (List Place)
  | _, [] => pure []
  | prms, a :: args => do
    let rest ← turnLocs prog f prms.tail args
    if ← argInTurn prog (some f) prms a then pure rest else
    match a with
    | .list t es | .withDrops (.list t es) .. => pure ((← elemLocs prog (.list t es)) ++ rest)
    | a => pure ((← lateLocs prog a) ++ rest)

/-- The places that the late getter `e` reads late (`lateLocs`), but those
of its arguments taken in their turn (`turnLocs`). -/
def getterLocs (prog : Program) (e : Expr) : CheckM (List Place) :=
  match e with
  | .call f args | .withDrops (.call f args) _ _ _ => do
    let .ok sig := callSig prog f | lateLocs prog e
    turnLocs prog f sig.params args
  | e => lateLocs prog e

mutual
/-- The places that the late getters of the operand `e` change once they
are called: those that a late getter takes `mut`, with those of the late
getters among its arguments, which it calls first, and those of the late
getters among the elements of a literal, but those of an argument
evaluated in its turn (`argInTurn`). -/
def slotChanges (prog : Program) : Expr → CheckM (List Place)
  | .withDrops e _ _ _ | .temp _ e => slotChanges prog e
  | .call f args => do
    unless lateGetter prog f do return []
    let .ok sig := callSig prog f | return []
    pure ((← changedArgs prog sig.params args) ++ (← slotChangesArgs prog (some f) sig.params args))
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
    if ← argInTurn prog callee prms e then pure rest
    else pure ((← slotChanges prog e) ++ rest)
end

/-- Whether `e` is an element of a place whose index is the call of a late
getter, wrapped with its drops or not (`intIndexGetter?`). -/
def indexGetterForm (prog : Program) : Expr → Bool
  | .place (.index _ i) | .withDrops (.place (.index _ i)) _ _ _ => getterCall prog i
  | _ => false

/-- The index of `e`, an element of an `Int` read late whose index is the
call of a late getter, which is called when the element is loaded. -/
def intIndexGetter? (prog : Program) : Expr → CheckM (Option Expr)
  | .place (.index q i) | .withDrops (.place (.index q i)) _ _ _ => do
    unless getterCall prog i do return none
    let t ← tryCatch (placeTy prog q) fun _ => pure .unknown
    pure (if t == .int then some i else none)
  | _ => pure none

/-- An event of the steps of an operation: the use of the references of
the group `g` ends, or a late getter changes the places `ps` while the
references of its own index, the group `own`, are in use. -/
inductive SlotEvent where
  | ends (g : Nat)
  | change (ps : List Place) (own : Nat)

/-- The references that an operation's operands located, in the order
they were located, each with the number of its group and its shapes
(`placeShapesOr`), and the number of groups so far. -/
structure SlotPlan where
  next : Nat := 0
  refs : Array (Nat × Place × List Shape) := #[]

/-- Adds the group of the references `ps`, and gives its number. -/
def SlotPlan.group (prog : Program) (pl : SlotPlan) (ps : List Place) :
    CheckM (SlotPlan × Nat) := do
  let mut refs := pl.refs
  for p in ps do
    refs := refs.push (pl.next, p, ← placeShapesOr prog p)
  pure ({ next := pl.next + 1, refs }, pl.next)

/-- The events of the late getter `e`: it reads its index, which a getter
`stored` back reads again once the operation is done, and then changes
what it takes `mut`. -/
def getterEvents (prog : Program) (pl : SlotPlan) (e : Expr) (stored : Bool) :
    CheckM (SlotPlan × List SlotEvent) := do
  let (pl, g) ← pl.group prog (← getterLocs prog e)
  let ch := SlotEvent.change (← slotChanges prog e) g
  pure (pl, if stored then [ch] else [.ends g, ch])

/-- The events of the element `e` of a literal that is neither a literal
nor a literal of one `Int`: a late getter is called, and any other element
copied then, or, in a literal `converted` to an `Int`, read once all its
getters are called; gives the events and the groups read so. -/
def leafEvents (prog : Program) (converted : Bool) (pl : SlotPlan) (e : Expr) :
    CheckM (SlotPlan × List SlotEvent × List Nat) := do
  if getterCall prog e then
    let (pl, ev) ← getterEvents prog pl e false
    pure (pl, ev, [])
  else
    let (pl, g) ← pl.group prog (← nestedLocs prog e)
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
literal `[x]` of one `Int` is read as `x` is (`intSingle?`). -/
def elementEvents (prog : Program) (converted : Bool) (pl : SlotPlan) (e : Expr) :
    CheckM (SlotPlan × List SlotEvent × List Nat) :=
  match intSingle? e with
  | some x => leafEvents prog converted pl x
  | none => match e with
    | .list _ es | .withDrops (.list _ es) _ _ _ => literalEvents prog converted pl es
    | e => leafEvents prog converted pl e
end

/-- The step of the operand `e` at the index `i` of an operation of order
`order`, and its events there. A late getter is called in its rank's step,
or in the step that reads the operands when it is stored back
(`loadsBack`); a literal is built in its turn, as a call of its elements
when its parameter is an `Int`; the getter in the index of an element of
an `Int` is called when the element is loaded; any other operand stops
being in use when it is copied, in the rank of copies, or when it is read
by value. -/
def operandEvents (prog : Program) (order : LoadOrder) (pl : SlotPlan) (i : Nat) (e : Expr) :
    CheckM (SlotPlan × Nat × List SlotEvent) := do
  let prm := order.param i
  let a := (intSingle? e).getD e
  match a with
  | .list _ es | .withDrops (.list _ es) _ _ _ => do
    let (pl, ev, read) ← literalEvents prog (prm.any (·.ty == .int)) pl es
    pure (pl, order.step prog i e, ev ++ read.map .ends)
  | a =>
    if getterCall prog a then
      let stored := loadsBack prog prm a
      let (pl, ev) ← getterEvents prog pl a stored
      pure (pl, if stored then order.stepAt i 2 else order.step prog i e, ev)
    else if let some g ← intIndexGetter? prog a then
      let stored := prm.any (·.conv == .mutable)
      let (pl, ev) ← getterEvents prog pl g stored
      pure (pl, order.stepAt i (if stored then 2 else 1), ev)
    else
      let (pl, g) ← pl.group prog (← lateLocs prog a)
      let r := order.rank prog i e
      let byValue := prm.any fun p => p.conv == .read && byValueIn prog p.ty
      pure (pl, order.stepAt i r, if r == 1 || byValue then [.ends g] else [])

/-- Rejects a reference among the operands `es` of an operation of order
`order` that one of its late getters invalidates while it is in use: one
into an element of a list that a place the getter changes holds
(`shapesInvalidated`). Nothing is checked when no late getter's change
waits for the operation and no operand is an element read late through a
late getter, a literal that holds one or such an element. -/
def settleSteps (prog : Program) (order : LoadOrder) (es : List Expr) : CheckM Unit := do
  let s ← get
  unless s.deferred.size > s.slotFrom ||
    es.any (fun e => indexGetterForm prog e || getterOperand prog e) do return
  let mut pl : SlotPlan := {}
  let mut ops : Array (Nat × List SlotEvent) := #[]
  let mut i := 0
  for e in es do
    let (pl', st, ev) ← operandEvents prog order pl i e
    pl := pl'
    ops := ops.push (st, ev)
    i := i + 1
  let mut ended : Array Bool := Array.replicate pl.next false
  for step in order.steps do
    for (st, ev) in ops do
      if st == step then
        for x in ev do
          match x with
          | .ends g => ended := ended.set! g true
          | .change ps own =>
            for q in ps do
              let ms ← placeShapesOr prog q
              for (g, p, os) in pl.refs do
                if g != own && !ended.getD g false && shapesInvalidated ms os then
                  flowThrow (CheckError.invalidatedReference p)

/-- Makes every change deferred since the operands of the operation being
checked started (`slotFrom`), in order. -/
def claimSlots (prog : Program) : CheckM Unit := do
  let s ← get
  let ds := s.deferred.extract s.slotFrom s.deferred.size
  unless ds.isEmpty do
    set { s with deferred := s.deferred.extract 0 s.slotFrom }
    for ps in ds do
      for q in ps do changePlace prog q

/-- Checks the steps of the operation of order `order` on the operands
`es` (`settleSteps`), then makes the changes of their late getters. -/
def settleOperands (prog : Program) (order : LoadOrder) (es : List Expr) : CheckM Unit := do
  settleSteps prog order es
  claimSlots prog

/-- Records the changes `own` of the call of `callee`, once its operands
`pending`, of order `order`, are taken and its steps checked: a late
getter that is an operand of an operation (`slotted`), but not an element
of a literal that stands, defers them to that operation, with those that
its own late getters deferred; any other call makes them, after those
that its own late getters deferred to it. -/
def recordCall (prog : Program) (late : Bool) (callee : Name) (pending : List Expr)
    (order : LoadOrder) (own : List Place) : CheckM Unit := do
  settleSteps prog order pending
  let s ← get
  if late && lateGetter prog callee && s.slotted && !s.standing then
    set { s with deferred := s.deferred.push own }
  else
    claimSlots prog
    for q in own do changePlace prog q

end MojoGrimoire.Check
