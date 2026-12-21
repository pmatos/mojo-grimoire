import MojoGrimoire.Check.State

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
into, or, for a reference bound to a place, of the slots of the part of
the place it is used through (#917).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- A step from a place to a part of it that another parameter, a local
variable or a returned reference can name. An element of an array is none. -/
inductive OriginStep where
  | element | field (name : Name)
  deriving DecidableEq

/-- An origin of a reference: the place that the reference points to or into,
and the steps that the program writes to get there, the last one first. The
steps tell an element of a list from one of an array, which the types on that
path cannot (`compareOrigins`). A call may return a reference to any part of
the places that its origin names, so such an origin is `whole`: a part of the
reference may lie anywhere in the place, and its place is the place itself,
so in `self.whole().n` it is `self`, with the steps `.field n` all the same
(#1589). -/
structure Origin where
  place : Place
  steps : List OriginStep
  whole : Bool := false
  deriving BEq

/-- Where the jumps out of a statement go, as the slots live there. Inside
the body of a loop with a `break` or a `continue` of its own
(`Slots.atLoop`), `brk` holds the slots live after the loop, where a
`break` goes, and `cont` those at its next test, where a `continue` goes
(#276). Inside the protected body of a `try` or a `finally`, `raised` holds
the slots live where the error of a `raise` goes: those its handler or
cleanup uses and those live after the statement (#1593). -/
structure Exits where
  brk : List Place := []
  cont : List Place := []
  raised : List Place := []

/-- Where the error of a `raise` goes: `out` of the function, where the
caller reads only the slots it keeps (`Slots.kept`); a `jump` to the
handler of the `try` around it (`Exits.raised`); or `through`, inside a
loop within a `try` or in the `else` clause of one, where the `raise` is
taken as an ordinary statement that the next one follows (#1593). -/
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
maps each reference bound to a place with no subscript on the way to that
place, with a reference it starts from replaced by its own target: a use
of a part of the reference is a use of that part of the place (#917).
`kept` holds
the `mut` parameters, `self` among them, whose values are dropped: the
caller reads them once the function returns, so they are live at every exit
(#251); so are the assigned parts of a `mut` or `out` parameter.
`returned` holds those of them that `return e` gives a new value: the
`self` of an initializer and its assigned parts, whose old value dies at
its last use, as for an assignment (`Slots.atReturn`, #673).
`refResult` holds in a function that returns a reference: its `return x`
only locates `x`, which it does not use (`retUses`, #1186).
`exits` holds where the jumps of the body go (`Exits`). `raising` says
where the error of a `raise` goes (`Raising`). -/
structure Slots where
  fieldwise : List (Name × List Name)
  parts : List Place
  aliases : List (Name × List Place)
  binds : List (Name × List Origin)
  targets : List (Name × Place)
  kept : List Place
  exits : Exits := {}
  returned : List Place := []
  refResult : Bool := false
  raising : Raising := .out

/-- The slots live at `return`, with or without a value: those the caller
reads (`kept`), but those that the value replaces (`returned`). -/
def Slots.atReturn (sl : Slots) (value : Option Expr) : List Place :=
  if value.isSome then sl.kept.filter (!sl.returned.contains ·) else sl.kept

/-- The slots that the caller reads when an error leaves the function: those
it keeps (`kept`), but the value that an initializer would have returned,
which dies before the error leaves, with the fields it holds. -/
def Slots.keptOut (sl : Slots) : List Place := sl.kept.filter (!sl.returned.contains ·)

/-- The slots live where the error of a `raise` goes, given those live
after it (`Raising`): out of the function, those the caller reads, but
the value that an initializer would have returned; to a handler,
`Exits.raised`; and through, those after it. -/
def Slots.raiseDest (sl : Slots) (after : List Place) : List Place :=
  match sl.raising with
  | .out => sl.keptOut
  | .jump => sl.exits.raised
  | .through => after

/-- Whether `c` heads the protected body of a `try` or of a `finally`. -/
def guardsBody (c : Expr) : Bool :=
  c == .call "$try" [] || c == .call "$finally" []

/-- The slots in the first block of an `if` headed by `c`: in the
protected body of a `try` or a `finally`, the error of a `raise` goes to
the slots `dest`, those that the handler or the cleanup uses and those
live after the statement. -/
def Slots.yesArm (sl : Slots) (c : Expr) (dest : List Place) : Slots :=
  if guardsBody c then { sl with raising := .jump, exits := { sl.exits with raised := dest } }
  else sl

/-- The slots in the second block of an `if` headed by `c`: in the `else`
clause of a `try`, whose handler lies behind it, a `raise` goes through. -/
def Slots.noArm (sl : Slots) (c : Expr) : Slots :=
  if c == .call "$success" [] then { sl with raising := .through } else sl

/-- The slots in the body of a loop: a `raise` inside a `try` goes
through, since the loop's liveness is found once for all that follows it. -/
def Slots.inLoop (sl : Slots) : Slots :=
  if sl.raising == .jump then { sl with raising := .through } else sl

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

/-- The slots that a use of the place `p` touches (`Slots.within`). A use
through a reference touches every slot it may point into, so that they
live as long as it is used; a use of a part of a reference bound to a
place touches that part of the place alone (`Slots.targets`, #917). -/
def Slots.of (sl : Slots) (p : Place) : List Place :=
  match sl.aliases.lookup (splitPlace p).1 with
  | some os =>
    match sl.targets.lookup (splitPlace p).1 with
    | some q => sl.within (graftPlace q (splitPlace p).2)
    | none => os
  | none => sl.within p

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

/-- The slots that an assignment to the slot `p` defines: `p` and the
assigned parts below it. -/
def Slots.defines (sl : Slots) (p : Place) : List Place :=
  p :: sl.parts.filter (belowPlace p ·)

/-- The slots that hold an assignment to the proper part `p` while it
writes: the variable and the assigned parts above it; for a part inside a
field of a variable that dies field by field, the field and the assigned
parts above it, and none for the field, which is a slot of its own. -/
def Slots.above (sl : Slots) (p : Place) : List Place :=
  match sl.fieldwise.lookup (splitPlace p).1, splitPlace p with
  | _, (_, []) | some _, (_, [_]) => []
  | some _, (x, f :: _) => .field (.var x) f :: sl.parts.filter fun q => belowPlace q p
  | none, (x, _) => .var x :: sl.parts.filter fun q => belowPlace q p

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
