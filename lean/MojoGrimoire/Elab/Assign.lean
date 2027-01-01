import MojoGrimoire.Check.Ownership
import MojoGrimoire.Elab.InPlace
import MojoGrimoire.Elab.Operations
import MojoGrimoire.Elab.Parts
import MojoGrimoire.Elab.Return
import MojoGrimoire.Elab.Temps
import MojoGrimoire.Elab.TryEarly

/-!
The elaboration of an assignment, for `MojoGrimoire.Elab.Elaborate`, and
the drops that end a statement. The indices of the target are evaluated
first; the old value dies with the values the value last uses, before or
at the store (`storeSplit`, #252); a slot that a reference the value
returns may point into dies after the statement's other values (#422).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The operands that the operation at the top of `e` reads where they are:
those of a call or a method call that it takes by reference, the receiver
among them, and those of an operator but `and` and `or`. -/
def topOperands (ctx : Ctx) (e : Expr) : List Expr :=
  match e with
  | .call f args => refOperands args (callModes ctx.prog f)
  | .callValue t c args => refOperands (c :: args) (valueModes ctx.prog t c)
  | .method p m args =>
    let ms := methodModes ctx.prog ctx.env p m args.length
    if receiverEvaluated p m then refOperands (.place p :: args) (ms.1 :: ms.2)
    else refOperands args ms.2
  | .binary op a b => if op == BinOp.and || op == BinOp.or then [] else [a, b]
  | .unary _ a => [a]
  | .copy p => [.place p]
  | _ => []

/-- The slots the top operation of `e` reads where they are (`topOperands`),
including what the references its other operands return point into. -/
def topDirect (ctx : Ctx) (e : Expr) : List Place :=
  (topOperands ctx e).foldl (fun acc o => union acc (match o with
    | .place q => ctx.sl.of q
    | o => locSlots ctx.prog ctx.sl ctx.env o)) []

/-- The places among the top operands of `e`. -/
def topPlaces (ctx : Ctx) (e : Expr) : List Place :=
  (topOperands ctx e).filterMap fun
    | .place q => some q
    | _ => none

/-- The places that the top operands of `e` read where they are, each
reference among them, a variable bound with `ref` or a call that returns a
reference, replaced by the places it may point into (`refPlaces`). -/
def topReads (ctx : Ctx) (e : Expr) : List Place :=
  (topOperands ctx e).foldl (fun acc o => union acc ((refPlaces ctx.prog ctx.sl ctx.env o).map (·.place))) []

/-- The places that the operation at the top of the elaborated `e`
destroys once it is done. -/
def topDrops : Expr → List Place
  | .withDrops _ _ early post => early ++ post
  | _ => []

/-- Whether `e` is the target of a pointer. -/
def readsPointee (ctx : Ctx) : Expr → Bool
  | .method p m _ => pointeeMethod m && (placeTyOf ctx.prog ctx.env p).any isPointer
  | _ => false

/-- Whether a reference that the call at the top of `e` returns may point to
the place `p`, to a part of it, or to what holds it. -/
def mayRefer (ctx : Ctx) (p : Place) (e : Expr) : Bool :=
  returnsRef ctx.prog ctx.env e && (refPlaces ctx.prog ctx.sl ctx.env e).any (overlaps p ·.place)

/-- Whether the assignment `p = e` makes a bit copy (`bitCopied`) through a
reference that may point to `p`: the store then makes the copy, after the old
value of `p` and all that `e` last uses have died. -/
def copiesLast (ctx : Ctx) (p : Place) (e : Expr) : Bool :=
  mayRefer ctx p e && (placeTyOf ctx.prog ctx.env p).any (bitCopied ctx.prog)

/-- The slots of `d` that die before the store, in the order of `owned`,
when the value of `e` waits until they have died: the top operation of `e`
reads the old value of `p` where it is (#252), directly or, for a slot,
through a reference (#453), or it is a call that may raise (`raisesAtTop`).
It is `none` otherwise. An old whole slot is among them, and dies in its
place. When the store reads a reference that `e` gives, only those that die
before the old slot are, since the store then copies. An old field dies in
the place of its variable, and an element's or a reference's old value dies
at the store, after the rest. -/
def storeSplit (ctx : Ctx) (p : Place) (e e' : Expr) (d : List Place) : Option (List Place) :=
  let before (x : Place) :=
    if ctx.owned.contains x then d.filter (ctx.owned.takeWhile (· != x)).contains else []
  let raising := raisesAtTop ctx.prog (placeTyOf ctx.prog ctx.env) e
  let waits := (locSlots ctx.prog ctx.sl ctx.env e).isEmpty
  let copied := returnsRef ctx.prog ctx.env e && !copiesLast ctx p e
  if ctx.sl.isSlot p then
    if raising && waits then some d
    else if !(topReads ctx e).any (overlaps p) then none
    else if d.contains p then some (if waits || copied then d else before p)
    else if !copied && (topDrops e').contains p then some d
    else none
  else if (ctx.sl.aliases.lookup (splitPlace p).1).isNone && !splitPlace.indexed p then
    let h := (splitPlace p).1
    if raising && waits then some (d.filter fun q => (splitPlace q).1 != h)
    else if (topPlaces ctx e).any (overlaps p) then
      if copied && !mayRefer ctx p e then none else some (before (.var h))
    else if readsPointee ctx e && (refPlaces ctx.prog ctx.sl ctx.env e).any (overlaps p ·.place) then some d
    else none
  else
    let located := if (ctx.sl.aliases.lookup (splitPlace p).1).isSome then locSlots ctx.prog ctx.sl ctx.env e else []
    if raising && waits || (ctx.sl.of p).any (union (topDirect ctx e) located).contains then some d else none

/-- The values that the operation at the top of `e` destroys once it is
done, before the temporaries that it borrows: the parameters among what it
last uses (`splitPost`). -/
def topEarly : Expr → List Place
  | .withDrops _ _ early _ => early
  | _ => []

/-- The operation `e` with no drops once it is done before its borrowed
temporaries (`topEarly`). -/
def clearEarly : Expr → Expr
  | .withDrops x pre _ post => .withDrops x pre [] post
  | e => e

/-- Whether `p` is a field that is no slot of its own, and whose old value the
call at the top of `e` reads but the reference that it returns cannot refer
to: the old value then dies once the call is done, before the copy. -/
def replacesField (ctx : Ctx) (p : Place) (e : Expr) : Bool :=
  returnsRef ctx.prog ctx.env e && !ctx.sl.isSlot p && p.isPath &&
    (ctx.sl.aliases.lookup (splitPlace p).1).isNone &&
    (topPlaces ctx e).any (overlaps p) && !mayRefer ctx p e

/-- The operation `e`, which destroys the places `ps` last once it is done. -/
def dropsLast : List Place → Expr → Expr
  | [], e => e
  | ps, .withDrops e pre early post => .withDrops e pre early (post ++ ps)
  | ps, e => .withDrops e [] [] ps

/-- The value of an assignment, which destroys `ds` once it is read. A
variable that the target may be, `over`, is copied, and does not move into
itself (`MojoGrimoire.Elab.movedCopy?`). -/
def beforeStore (over : Bool) (e : Expr) : List Place → Expr
  | [] => if over && e matches .place (.var _) then .withDrops e [] [] [] else e
  | ds => .withDrops (.withDrops e [] [] []) (outerOnly ds) [] []

/-- The owned slots that a reference that the operation at the top of `e`,
a call or a method call, returns may point into (`locSlots`), in the order
of `owned`. A `var` declaration that copies the reference's value, and an
assignment that stores it, read the reference at the statement, so these
slots die after the statement's other values (#422). A `ref` binding and
an expression statement only locate a returned reference, and `_ = e`
discards it, so they keep no slot (#523, #250). -/
def keptSlots (ctx : Ctx) : Expr → List Place
  | e@(.call ..) | e@(.method ..) =>
    ctx.owned.filter (locSlots ctx.prog ctx.sl ctx.env e).contains
  | _ => []

/-- The statements that drop the slots `d`, those that each group of `kept`
keeps after the others, and the first group's last: a group keeps its slots
and the slots that hold one of them. Within a group they die in the order of
`owned`. -/
def dropGroups (owned : List Place) (ifPresent : Place → Bool) :
    List (List Place) → List Place → List Stmt
  | [], d => drops owned d ifPresent
  | kept :: rest, d =>
    let holds (q : Place) := kept.any fun k => k == q || belowPlace q k
    dropGroups owned ifPresent rest (d.filter fun q => !holds q) ++
      drops owned (d.filter holds) ifPresent

/-- The statements that drop the slots `d` that die at a statement, in the
order of the groups `kept` (`dropGroups`), such as the slots that a reference
its operation returns keeps until the statement reads it (#407, #422). A part
that a dying slot holds dies with it, whichever group it falls in (#396). -/
def dropsAfter (ctx : Ctx) (kept : List (List Place)) (d : List Place)
    (ifPresent : Place → Bool := fun _ => false) : List Stmt :=
  dropGroups ctx.owned ifPresent kept (outerOnly (ctx.owned.filter d.contains))

/-- The slots that the store of the value `e` reads: those of a place, and
those that a reference that a call returns may point into. -/
def storedSlots (ctx : Ctx) : Expr → List Place
  | .place q => locSlots ctx.prog ctx.sl ctx.env (.place q)
  | e => keptSlots ctx e

/-- The slots that the indices of the target `p` read after the value of the
assignment is evaluated, the outermost index first: each is an index into an
`Int`, whose setter takes it as an argument (#127, #1538). Unless `getters`
holds, those that a getter read late in such an index reads are left out,
but for what a reference that it returns may point into: the getter destroys
what it last uses itself, before it is called (#1582). -/
def lateIndexSlots (ctx : Ctx) (getters : Bool) : Place → List (List Place)
  | .var _ | .deref .. => []
  | .field p _ | .transferred p => lateIndexSlots ctx getters p
  | .index p i =>
    let inner := lateIndexSlots ctx getters p
    if (placeTyOf ctx.prog ctx.env p).any (·.isNum) then
      ((leaves i).map fun e =>
        if getters || !isGetter ctx.prog e then loadPlaces ctx e
        else if lateValue ctx.prog e then [] else storedSlots ctx e).flatten :: inner
    else inner

/-- The operand `e`, elaborated, which destroys `ps` before the values that
it destroys before its call. -/
def dropsFirst (ps : List Place) : Expr → Expr
  | .withDrops e pre early post => .withDrops e (ps ++ pre) early post
  | e => .withDrops e ps [] []

/-- The base of the element of an `Int` that an assignment stores into, when
it is such an element itself, elaborated, and those of the slots `due` that
it destroys. The outer element is written back into the inner one, whose
getter is called again to find it: what the store and the outer indices read
for the last time dies right before that call, but not what the getter
`reads` too. `own` gives what each index of the place reads, the outermost
first (#1582). -/
def writeBack (prog : Program) (reads : Expr → List Place) :
    List (List Place) → List Place → Place → Place × List Place
  | own, due, .index q e =>
    if isGetter prog (boundOperand e) then
      let now := diff due (reads e)
      (.index q (dropsFirst now e), now)
    else
      let r := writeBack prog reads own.tail (union due (own.headD [])) q
      (.index r.1 e, r.2)
  | _, _, q => (q, [])

/-- The target of an assignment, elaborated, with what dies before the inner
element is found again when it is an element of an `Int` (`writeBack`). -/
def writeTarget (prog : Program) (reads : Expr → List Place) (own : List (List Place))
    (due : List Place) : Place → Place × List Place
  | .index q i =>
    let r := writeBack prog reads own due q
    (.index r.1 i, r.2)
  | q => (q, [])

/-- The hidden variables of the temporaries in the indices of the place `p`. -/
def indexTemps : Place → List Place
  | .var _ | .deref .. => []
  | .field p _ | .transferred p => indexTemps p
  | .index p i => indexTemps p ++ tempsIn i

/-- The slots that the assignment `p = e` gives a new value and whose old one
must outlive `e`, which the call then copies and does not take, when the
statement may raise: all of them when one is still used where the error goes
(`Slots.raiseDest`), and those of a field, since its variable then dies
whole. -/
def oldKept (ctx : Ctx) (p : Place) (e : Expr) : List Place :=
  let old := if ctx.sl.isSlot p then ctx.sl.defines p else []
  if stmtRaises ctx.prog (.assign p e) && (!(p matches .var _) || old.any ctx.sl.raiseDest.contains) then old else []

/-- The elaboration of the assignment `p = e`, given the slots live after
it and those of the target whose old value must outlive `e`, `old`
(`oldKept`). The indices of `p` are evaluated first, and a slot whose last use is
one of them dies there (#306), but what an index into an `Int` reads late
(`lateIndexSlots`) dies after the store, or before the getter of an inner
index is called again (`writeBack`). A getter there destroys what it last
uses itself, unless the store reads it of `e` or another such index reads it
(#1582). The old value dies with
the values `e` last uses, before or at the store, unless it dies at the top
of `e` too (`storeSplit`).

A value passed in registers, such as an `Int`, is stored once it is there.
So the slots that die after it die in this order, however they are declared:
what `e` used, what the outermost late index reads, what the store reads of
`e` (`storedSlots`), what the other late indices read, from the outside in,
and the variable that holds the target (#1538). Any other
value is built in the target, and its slots die in the order of `owned`. When
`e` reads the old value or returns a reference, the target dies after the
other slots, together with what such a reference may point into: a whole slot
with its new value and the assigned parts it holds (#252), or the variable
that holds an assigned part or an element (#453). The other parts of such a
variable stay live while `e` is evaluated, so that it dies whole, even when
they are a parameter's (#453). -/
def elabAssignWith (ctx : Ctx) (old : List Place) (p : Place) (e : Expr) (after : List Place) : List Stmt :=
  let sl := ctx.sl
  let target := if sl.isSlot p then sl.above p else sl.named p
  let x := (splitPlace p).1
  let held := if target.isEmpty || after.any (fun r => (splitPlace r).1 == x) then [] else
    (sl.partsUnder x).filter fun r => r != p && !belowPlace p r
  let levels := lateIndexSlots ctx true p
  let loads := levels.flatten
  -- What two of the late indices read outlives both.
  let shared r := (levels.filter (·.contains r)).length > 1
  let late := (lateIndexSlots ctx false p).zipWith (fun own all => union own (all.filter shared)) levels
  let read := late.flatten
  let live := union (union (union (diff after (if sl.isSlot p then sl.defines p else [])) target) held) loads
  let defer := match p with | .index q _ => (placeTyOf ctx.prog ctx.env q).any (·.isNum) | _ => false
  let valueUses := if defer then union (diff (uses sl e) (diff loads read)) (storedSlots ctx e)
    else uses sl e
  let (q, pending) := elabPlace ctx p (union after (union valueUses read)) defer
  -- A temporary of a late index is among what the store reads, and does not stay for that.
  let pending := union pending (diff (diff (indexTemps p).reverse after) (placeDrops q))
  -- A call destroys what it last uses itself, before a late index is read.
  let top := !defer || e matches .list .. || returnsRef ctx.prog ctx.env e
  let e' := elabExpr (ctx.stored (copiesLast ctx p e) e) top e (union live old)
  let atStore := if splitPlace.indexed p && (buildPlaces ctx e).isSome then topEarly e'.out else []
  let gone := diff e'.dropped atStore ++ consumedIn ctx e ++ consumedIndex ctx p ++ placeDrops q
  let out := dropsLast (if replacesField ctx p e then [p] else [])
    (buildInPlace ctx q e (if atStore.isEmpty then e'.out else clearEarly e'.out))
  let dead := union (union (diff (dying sl (.assign p e) gone after)
    (retained sl ctx.mustWrite after (.assign p e))) pending) atStore
  let d := ctx.owned.filter (diff e'.uses (union (moves sl e) (union gone live))).contains
  let guarded := (union pending (partlyMoved ctx (.assign p e))).contains
  let stored := (placeTyOf ctx.prog ctx.env p).any (byValueIn ctx.prog)
  -- What dies before the inner element is found again.
  let holds (ks : List Place) (r : Place) := ks.any fun k => k == r || belowPlace r k
  let tops := (outerOnly (ctx.owned.filter dead.contains)).filter fun r =>
    !guarded r && !holds (p :: target ++ held ++ pending) r
  let own := late.map fun ks => tops.filter (holds ks)
  let first := tops.filter fun r => holds (uses sl e) r && !holds (levels.flatten ++ storedSlots ctx e) r
  let due := union (union first (own.headD [])) (tops.filter (holds (storedSlots ctx e)))
  let back := writeTarget ctx.prog (loadPlaces ctx) own.tail (if defer then due else []) q
  let dead := dead.filter fun r => !underAny back.2 r
  -- A pointer reads nothing of what it may point to.
  let returned := if (placeTyOf ctx.prog ctx.env p).any isPointer then [] else keptSlots ctx e
  let kept := if stored then (p :: target) :: (late.drop 1).reverse ++ storedSlots ctx e :: late.take 1 else [p :: target ++ returned]
  -- What a copy through a reference reads dies before the value that it
  -- replaces, but with the variable that holds both, if that dies too.
  let through := (sl.aliases.lookup x).isSome || readsPointee ctx e
  match (storeSplit ctx p e e'.out d).map fun pre =>
      if through then pre.filter fun r => !dead.any (belowPlace · r)
      else if mayRefer ctx p e && !copiesLast ctx p e then pre else diff pre (locSlots ctx.prog sl ctx.env e) with
  | none =>
    .assign back.1 out :: dropsAfter ctx (if stored || !returned.isEmpty then kept else []) dead guarded
  | some pre =>
    .assign back.1 (beforeStore through out pre) ::
      dropsAfter ctx kept (dead.filter fun r => r == p || !underAny pre r) fun r => r != p && guarded r

/-- The elaboration of the assignment `p = e`, given the slots live after it
(`elabAssignWith`). -/
def elabAssign (ctx : Ctx) (p : Place) (e : Expr) (after : List Place) : List Stmt :=
  elabAssignWith ctx (oldKept ctx p e) p e after

end MojoGrimoire.Elab
