import MojoGrimoire.Elab.BlockScope
import MojoGrimoire.Check.PointerMethods
import MojoGrimoire.Check.Quick.Union
import MojoGrimoire.Core.Way

/-!
The slots of a function, the units that ASAP elaboration destroys on their
own, and the slots that a use, an assignment or a transfer of a place
touches.

A slot is a variable, except for `self` in a `__deinit__` and a `deinit`
parameter of a method, whose fields are slots of their own, since Mojo
destroys the fields of a value being destroyed one by one, each after its
own last use (#842). A field that the body assigns is a slot of its own
too (`parts`), in any function, a field inside a field of such a parameter
among them (#916): an assignment replaces the field's value, so the old
value dies at its last use, which may lie before the assignment (#396). A
use of a field is a use of the variable and of each slot it may hold; a
use of the variable whole is a use of every slot in it. A reference bound
with `ref` is no slot: a use of it is a use of every slot it may point
into, or, for a reference with a direct target, of the slots of the part
of the target it is used through (#917).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Where the ways out of a statement go, as the slots live there. Inside
the body of a loop (`Slots.atLoop`), `brk` holds the slots live after the
loop, where a `break` goes, and `cont` those at its next test, where a
`continue` goes (#276). Inside a case of a `match`, `next` holds the slots
live at the cases after it, where a case that fails goes (#1810). Inside the protected body of a `try` or a `finally`,
`raised` holds the slots live where the error of a `raise` goes: those its
handler or cleanup uses and those live after the statement (#1593). Inside
that of a `finally`, `returned` holds those live where a `return` goes, and
every way starts with the cleanup (#1460). Inside a `try`, `around` holds the
slots live where an error of the whole `try` goes, as one of its `else`
clause does. -/
structure Exits where
  brk : List Place := []
  cont : List Place := []
  next : List Place := []
  raised : List Place := []
  returned : List Place := []
  around : List Place := []

/-- The slots live where the way `w` goes. -/
def Exits.at (x : Exits) : Way → List Place
  | .exit .breakLoop => x.brk
  | .exit .continueLoop => x.cont
  | .exit .nextCase => x.next
  | .raised => x.raised
  | .returned => x.returned
  | .around => x.around

/-- Where the error of a `raise` goes: `out` of the function, where the
caller reads only the slots it keeps (`Slots.kept`); a `jump` to the
handler or the cleanup around it (`Exits.raised`); or `through`, in the
`else` clause of a `try`, where the error passes the handler beside it and
goes where one of the whole `try` does (`Exits.around`, #1593). -/
inductive Raising where
  | out | jump | through
  deriving DecidableEq

/-- The slots of a function: `fieldwise` maps each parameter that dies in
it, `self` in a `__deinit__` or a `deinit` parameter of a method, to its
fields, which are slots of their own (#842). `parts` are the proper parts
of a variable that the body assigns, each a slot of its own, in the order of the fields of their
structs (#396). `aliases` maps each reference bound with `ref` to the slots
it may point into, and `binds` to the places themselves, with each
reference among them replaced by the places it may point into. `targets`
maps a reference bound to a variable or a path of fields to that place,
dropping a final `^`. If the root is an alias, it must itself have a
direct target, which replaces it.
A use of a part of the reference uses that part of the target (#917).
`kept` holds
the `mut` parameters, `self` among them, whose values are dropped: the
caller reads them once the function returns, so they are live at every exit
(#251); so are the assigned parts of a `mut` or `out` parameter.
`returned` holds the slots that `return e` gives a new value: the `self` of
an initializer and its assigned parts, whose old value dies at its last
use, as for an assignment (`Slots.atReturn`, #673), and `result`.
`result` holds the slot (`resultName`) of a pending return by value
when the type needs destruction and no `out` parameter supplies the result.
The caller reads it unless a cleanup leaves another way (#1460).
`refResult` holds in a function that returns a reference: its `return x`
only locates `x`, which it does not use (`retUses`, #1186).
`exits` holds where the ways out of a statement go (`Exits`). `raising` says
where the error of a `raise` goes (`Raising`), and `returning` whether a
`return` goes to a cleanup (`Exits.returned`). -/
structure Slots where
  fieldwise : List (Name × List Name)
  parts : List Place
  aliases : List (Name × List Place)
  binds : List (Name × List Origin)
  targets : List (Name × Place)
  kept : List Place
  exits : Exits := {}
  returned : List Place := []
  result : List Place := []
  refResult : Bool := false
  raising : Raising := .out
  returning : Bool := false
  /-- The variables that hold no value on some path here, found when a pointer to any origin asks
  for them (`MojoGrimoire.Elab.unvaluedAfter`, #1822). -/
  unvalued : Thunk (List Name) := .pure []
  /-- The variables in scope that hold a pointer to any origin, with what stands for their value. -/
  anywhere : List Name := []
  /-- The variables among these that are such a pointer themselves, so that looking at one leads to no place. -/
  looked : List Name := []
  scope : BlockTable.Scope := {}
  /-- The places that the brackets in the name of a callee, `V[origin_of(a)].make`, let its value point to
  (`namedPlaces`). -/
  callees : Name → List Place := fun _ => []

/-- Whether the place `p` is one of the variables `looked`, pointers to any origin, or what such a one gives when it
is moved on, as in `p.unsafe_offset(1)`. -/
def looksAtAny (looked : List Name) (p : Place) : Bool :=
  match p with
  | .var x | .transferred (.var x) | .deref _ (.temp x _) => looked.contains x
  | .deref _ (.method q m _) => movesPointer m && looksAtAny looked q
  | _ => false
termination_by structural p

/-- Whether the place `p` is itself a pointer to any origin (`looksAtAny`). -/
def Slots.looksAt (sl : Slots) (p : Place) : Bool := looksAtAny sl.looked p

/-- The slots live where a `return` goes: at the cleanup around it, or out
of the function, where the caller reads those it keeps. -/
def Slots.retDest (sl : Slots) : List Place := if sl.returning then sl.exits.returned else sl.kept

/-- The slots live at `return`, with or without a value: those live where it
goes (`Slots.retDest`), but those that the value replaces (`returned`). -/
def Slots.atReturn (sl : Slots) (value : Option Expr) : List Place :=
  if value.isSome then sl.retDest.filter (!sl.returned.contains ·) else sl.retDest

/-- The slots that the caller reads when an error leaves the function: those
it keeps (`kept`), but the value that an initializer would have returned,
which dies before the error leaves, with the fields it holds. -/
def Slots.keptOut (sl : Slots) : List Place := sl.kept.filter (!sl.returned.contains ·)

/-- The way by which the way `w` of a statement goes on, past a cleanup: an
error as `raising` says, and a `return` to the cleanup around it; none when it
leaves the function. -/
def Slots.wayOn (sl : Slots) : Way → Option Way
  | .exit k => some (.exit k)
  | .raised => match sl.raising with
    | .out => none
    | .jump => some .raised
    | .through => some .around
  | .returned => if sl.returning then some .returned else none
  | .around => none

/-- The slots that the caller reads when the way `w` leaves the function: a
`return` takes the value it has made with it (`Slots.result`). -/
def Slots.keptBy (sl : Slots) : Way → List Place
  | .raised => sl.keptOut
  | .returned => sl.result ++ sl.kept
  | _ => []

/-- The slots live where the way `w` goes on to from the cleanup of a
`finally`: at the way that it takes on from there (`Slots.wayOn`), or out of
the function. -/
def Slots.wayDest (sl : Slots) (w : Way) : List Place :=
  match sl.wayOn w with
  | some v => sl.exits.at v
  | none => sl.keptBy w

/-- The slots live where the error of a `raise` goes (`Raising`): out of the
function, those the caller reads, but the value that an initializer would have
returned; to a handler, `Exits.raised`; and through, `Exits.around`. -/
def Slots.raiseDest (sl : Slots) : List Place := sl.wayDest .raised

/-- Where the ways out of the first block of an `if` headed by `c` go,
given the slots `no` live at its second block for those live after it, and
those live after the statement. Under `$finally`, each way starts with the
cleanup and then goes on to its own destination (`Slots.wayDest`); under
`$leaving`, each way but that of an error does (#1821). Under
`$try`, an error goes to the handler, and one that passes it where an error of
the statement goes. Under `casesHead`, a case that fails goes to the second
block. Any other block keeps the ways of the statement. -/
def Slots.armExits (sl : Slots) (c : Expr) (no : List Place → List Place) (after : List Place) : Exits :=
  let through (w : Way) := no (sl.wayDest w)
  if c == .call "$finally" [] then
    ⟨through (.exit .breakLoop), through (.exit .continueLoop), through (.exit .nextCase), through .raised,
      through .returned, through .around⟩
  else if c == .call "$leaving" [] then
    ⟨through (.exit .breakLoop), through (.exit .continueLoop), through (.exit .nextCase), sl.exits.raised,
      through .returned, through .around⟩
  else if c == .call "$try" [] || c == .call "$success" [] then
    { sl.exits with raised := no after, around := sl.raiseDest }
  else if c == casesHead then { sl.exits with next := no after }
  else sl.exits

/-- What follows the end of the first block of an `if` headed by `c`: the
cleanup of a `finally` or a `$leaving` and the `else` clause of a `try`, which come next and
have `no` before them, and otherwise what is live after the statement. -/
def blockEnd {α : Type} (c : Expr) (no after : α) : α :=
  if c == .call "$finally" [] || c == .call "$success" [] || c == .call "$leaving" [] then no else after

/-- The slots in the first block of an `if` headed by `c`: in the protected
body of a `try`, an error goes where `x` says, one of an `else` clause in it
too, in that of a `finally` every way does, and in a case of a `match` a
failure does. -/
def Slots.yesArm (sl : Slots) (c : Expr) (x : Exits) : Slots :=
  if c == .call "$finally" [] then { sl with raising := .jump, returning := true, exits := x }
  else if c == .call "$leaving" [] then { sl with returning := true, exits := x }
  else if c == .call "$try" [] then
    { sl with raising := .jump, exits := { sl.exits with raised := x.raised, around := x.around } }
  else if c == casesHead then { sl with exits := { sl.exits with next := x.next } }
  else sl

/-- The slots in the second block of an `if` headed by `c`: in the `else`
clause of a `try`, or in what runs as its body is left without an error
(`$leaving`), whose handler lies behind it, a `raise` goes through. -/
def Slots.noArm (sl : Slots) (c : Expr) : Slots :=
  if c == .call "$success" [] || c == .call "$leaving" [] then { sl with raising := .through } else sl

/-- The slots in the body of a loop whose `break` goes on with the slots
`brk` and whose `continue` with `cont`. -/
def Slots.atLoop (sl : Slots) (brk cont : List Place) : Slots :=
  { sl with exits := { sl.exits with brk := brk, cont := cont } }

/-- Whether the way `w` reads its destination in `Slots.exits`: an error or
a `return` that leaves the function does not. -/
def Slots.jumps (sl : Slots) : Way → Bool
  | .exit _ => true
  | .raised => sl.raising == .jump
  | .returned => sl.returning
  | .around => true

/-- The way that goes on from a cleanup reads its destination. -/
theorem wayOn_jumps {sl : Slots} {w v : Way} (h : sl.wayOn w = some v) : sl.jumps v = true := by
  unfold Slots.wayOn at h
  split at h
  · cases h; rfl
  · split at h <;> cases h <;> simp_all [Slots.jumps]
  · split at h <;> cases h; assumption
  · cases h

/-- A condition that is one private head is not another. -/
theorem head_ne {c e f : Expr} (h : (c == e) = true) (ne : e.beq f = false) : (c == f) = false := by
  rw [(Expr.beq_iff c e).mp h]; exact ne

/-- How the place `q` lies relative to the slot `p`: `q` is `p` or a part
of it, or `p` is a part of `q`. -/
def placeOverlaps (p q : Place) : Bool :=
  let (x, a) := splitPlace p
  let (y, b) := splitPlace q
  x == y && (a.isPrefixOf b || b.isPrefixOf a)

/-- Whether the slot `q` is strictly below the slot `p`: a part of it, not
it. -/
def belowPlace (p q : Place) : Bool :=
  let (x, a) := splitPlace p
  let (y, b) := splitPlace q
  x == y && a != b && a.isPrefixOf b

/-- A place is not below itself. -/
@[simp] theorem belowPlace_self (p : Place) : belowPlace p p = false := by
  unfold belowPlace
  cases splitPlace p with
  | mk x a => simp

/-- The assigned parts of the variable `x`, in field order. -/
def Slots.partsUnder (sl : Slots) (x : Name) : List Place :=
  sl.parts.filter fun q => (splitPlace q).1 == x

/-- The assigned parts below the slot `p`, in field order: those of a
variable, or those inside a field of a variable that dies field by field
(#916). -/
def Slots.partsIn (sl : Slots) (p : Place) : List Place :=
  sl.parts.filter (belowPlace p ·)

/-- The slots that a use of the place `p`, which no reference starts from,
touches: the slot of its variable, or, for a parameter that dies field by
field, the slot of the field it is in, or every field's slot for the
parameter itself, and then every assigned part that holds `p` or lies in
it, a part inside a field of such a parameter among them (#916). -/
def Slots.within (sl : Slots) (p : Place) : List Place :=
  match sl.fieldwise.lookup (splitPlace p).1, splitPlace p with
  | some fs, (x, []) => fs.map (.field (.var x) ·) ++ sl.parts.filter (placeOverlaps p)
  | some _, (x, f :: _) => .field (.var x) f :: sl.parts.filter (placeOverlaps p)
  | _, (x, _) => .var x :: sl.parts.filter (placeOverlaps p)

/-- The place `q` followed by the fields `path`. -/
def graftPlace (q : Place) (path : Path) : Place := partPlace (splitPlace q).1 ((splitPlace q).2 ++ path)

/-- The name under which `Slots.aliases` keeps what the pointers in the struct
`x` point to. The struct has a slot of its own too (#1822). -/
def heldAlias (x : Name) : Name := "$held " ++ x

open BlockTable

def Slots.alias (sl : Slots) : Name → Option (List Place) :=
  BlockTable.read sameAliases sl.scope.aliases sl.aliases

def Slots.target (sl : Slots) : Name → Option Place :=
  BlockTable.read sameTargets sl.scope.targets sl.targets

theorem Slots.alias_eq (sl : Slots) (x : Name) : sl.alias x = sl.aliases.lookup x :=
  rfl

theorem Slots.target_eq (sl : Slots) (x : Name) : sl.target x = sl.targets.lookup x :=
  rfl

/-- What the pointers in the struct that the place `p` starts from point to. -/
def Slots.held (sl : Slots) (p : Place) : List Place :=
  (sl.alias (heldAlias (splitPlace p).1)).getD []

/-- The slots that a use of the place `p` touches (`Slots.within`). A use of a
struct that holds pointers touches their targets too (`heldAlias`). A use
through a reference without a direct target touches every slot it may
point into. With a direct target, it touches the corresponding part of
that target and what its pointers may point to (`Slots.targets`, #917). -/
def Slots.of (sl : Slots) (p : Place) : List Place :=
  match sl.alias (splitPlace p).1 with
  | some os =>
    match sl.target (splitPlace p).1 with
    | some q => sl.within (graftPlace q (splitPlace p).2) ++ sl.held q
    | none => os
  | none => sl.within p ++ sl.held p

/-- The slots that naming the place `p` as a value reads. That of a pointer to any origin is no use of what it
may point to. -/
def Slots.named (sl : Slots) (p : Place) : List Place := if sl.looksAt p then [] else sl.of p

/-- The slots that `_ = p` uses. It looks at what holds pointers to any origin, and leads to no place. -/
def Slots.discarded (sl : Slots) (p : Place) : List Place :=
  match p with
  | .var x => if sl.anywhere.contains x then (if (sl.aliases.lookup x).isSome then [] else sl.within p) else sl.of p
  | p => sl.of p

/-- Whether `p` is the assigned part `q`, whatever its `p^` or index on the
way: the place of its variable and path. -/
def Slots.isPart (sl : Slots) (p : Place) : Bool :=
  sl.parts.any fun q => splitPlace q == splitPlace p

/-- The place of the slot `p` itself, without a `p^` on the way. -/
def slotPlace (p : Place) : Place :=
  partPlace (splitPlace p).1 (splitPlace p).2

/-- Whether the place `p` is a slot, so that transferring it or assigning to
it moves or defines the slot: a whole variable, a field of a parameter that
dies field by field, or a proper part that the body assigns. A reference is
not a slot: assigning to it writes through it. -/
def Slots.isSlot (sl : Slots) (p : Place) : Bool :=
  if (sl.aliases.lookup (splitPlace p).1).isSome then false else
  match sl.fieldwise.lookup (splitPlace p).1, p with
  | some _, .var _ => false
  | some _, .field (.var _) _ => true
  | _, .var _ => true
  | _, _ => !splitPlace.indexed p && sl.isPart p

def Slots.indexedSlot (sl : Slots) (p : Place) : Bool :=
  if (sl.alias (splitPlace p).1).isSome then false else
  match sl.fieldwise.lookup (splitPlace p).1, p with
  | some _, .var _ => false
  | some _, .field (.var _) _ => true
  | _, .var _ => true
  | _, _ => !splitPlace.indexed p && sl.isPart p

@[csimp] theorem Slots.isSlot_eq_indexed : Slots.isSlot = Slots.indexedSlot := by
  funext sl p
  rfl

/-- The slots that an assignment to the slot `p` defines: `p` and the
assigned parts below it. -/
def Slots.defines (sl : Slots) (p : Place) : List Place :=
  p :: sl.parts.filter (belowPlace p ·)

/-- The slots that hold an assignment to the proper part `p` while it
writes: the variable and the assigned parts above it; for a part inside a
field of a variable that dies field by field, the field and the assigned
parts above it, and none for the field, which is a slot of its own. What the
pointers in the variable point to outlives it. -/
def Slots.above (sl : Slots) (p : Place) : List Place :=
  match sl.fieldwise.lookup (splitPlace p).1, splitPlace p with
  | _, (_, []) | some _, (_, [_]) => []
  | some _, (x, f :: _) => .field (.var x) f :: sl.parts.filter fun q => belowPlace q p
  | none, (x, _) => .var x :: (sl.parts.filter fun q => belowPlace q p) ++ sl.held p

/-- The slots that a transfer of `p` moves away: the slot itself and the
assigned parts below it. -/
def Slots.movesOf (sl : Slots) (p : Place) : List Place :=
  sl.defines (slotPlace p)

/-- The slots of a transfer of `p` for liveness: those it moves away whole,
every field's slot for a parameter that dies field by field, or, with
`partsOnly`, those that may hold no value once it moves a proper part,
whose drops then check the slot first. -/
def transferSlots (sl : Slots) (p : Place) (partsOnly := false) : List Place :=
  if sl.isSlot p then
    if partsOnly && (splitPlace p).2.isEmpty then [] else sl.movesOf p
  else if partsOnly || (sl.fieldwise.lookup (splitPlace p).1).isSome && (splitPlace p).2.isEmpty then
    sl.of p
  else []

end MojoGrimoire.Elab
