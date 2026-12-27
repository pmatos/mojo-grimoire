/-!
The hash table of a dictionary or a set (#1770). A program sees the order
in which its keys were first stored when it loops over them, and the order
of the table's slots when its entries are copied or destroyed.

A table has a power of two of slots, at least 16. The entry of a hash goes
to the slot whose number is the hash modulo the number of slots, or to the
next one after it, round the end, that was never used. The slot of a
removed entry stays used, and holds no other. An operation that may add an
entry first makes room when 7/8 of the slots have been used
(`HashTable.withRoom`).

The entry is a parameter here: a dictionary's is a pair of a key and a
value, and a set's an element. Which stored key equals another is for the
program to say, by the keys' own `__eq__`, so the table only gives the
entries to ask, those with an equal hash (`HashTable.candidates`). The rule
was found by probing alone (`tests/sweep/dict/README.md`, point 8).
-/

namespace MojoGrimoire.Core

/-- A slot of a table: never used, used by an entry that was removed, or
holding an entry and the hash of its key. -/
inductive HashSlot (α : Type) where
  | free
  | removed
  | full (hash : UInt64) (entry : α)
  deriving DecidableEq, Repr

namespace HashSlot

variable {α : Type}

/-- Whether the slot was never used. -/
def isFree : HashSlot α → Bool
  | .free => true
  | _ => false

/-- The entry that the slot holds, if any. -/
def entry? : HashSlot α → Option α
  | .full _ e => some e
  | _ => none

/-- The slot with its entry changed by `f`. -/
def map {β : Type} (f : α → β) : HashSlot α → HashSlot β
  | .free => .free
  | .removed => .removed
  | .full h e => .full h (f e)

end HashSlot

/-- A table: its slots, and the numbers of those that hold an entry, in the
order in which the entries were added. The slot of a removed entry keeps its place
there until the table packs its order (`packed`). -/
structure HashTable (α : Type) where
  slots : Array (HashSlot α)
  order : List Nat
  deriving DecidableEq, Repr

namespace HashTable

variable {α : Type}

/-- The slots of a new table that has room for `n` entries: the least power
of two, but at least 16, of which `n` is at most 7/8. -/
def slotsFor (n : Nat) : Nat := max 16 ((8 * n + 6) / 7).nextPowerOfTwo

/-- The slots that `slotsFor` gives are enough. -/
theorem slotsFor_room (n : Nat) : 8 * n ≤ 7 * slotsFor n := by
  have := Nat.le_nextPowerOfTwo ((8 * n + 6) / 7)
  unfold slotsFor
  omega

/-- A table of `size` slots, all free. -/
def ofSize (size : Nat) : HashTable α := ⟨.replicate size .free, []⟩

/-- The empty table with room for `n` entries. One that is made without
saying how many has 16 slots. -/
def empty (n : Nat := 0) : HashTable α := ofSize (slotsFor n)

/-- The number of slots. -/
def size (t : HashTable α) : Nat := t.slots.size

/-- The number of entries. -/
def length (t : HashTable α) : Nat := t.slots.countP (·.entry?.isSome)

/-- The entry in the slot `i`, if it holds one. -/
def entry? (t : HashTable α) (i : Nat) : Option α := t.slots[i]? >>= HashSlot.entry?

/-- The slots that hold an entry, in the order in which their keys were first stored. -/
def live (t : HashTable α) : List Nat := t.order.filter fun i => (t.entry? i).isSome

/-- The entries in the order in which their keys were first stored, which a
loop and `print` follow. -/
def entries (t : HashTable α) : List α := t.order.filterMap t.entry?

/-- The entries in the order of their slots, in which they are copied and
destroyed. -/
def bySlot (t : HashTable α) : List α := t.slots.toList.filterMap HashSlot.entry?

/-- Every slot, from the one that the hash `h` names, round the end. -/
def probe (t : HashTable α) (h : UInt64) : List Nat :=
  (List.range t.size).map fun k => (h.toNat + k) % t.size

/-- The slots whose entries may have the key whose hash is `h`, each with
its entry, in the order in which `__eq__` is asked: those with that hash,
up to the first free slot. -/
def candidates (t : HashTable α) (h : UInt64) : List (Nat × α) :=
  ((t.probe h).takeWhile fun i => !(t.slots[i]?.all HashSlot.isFree)).filterMap fun i =>
    match t.slots[i]? with
    | some (HashSlot.full h' e) => if h' == h then some (i, e) else none
    | _ => none

/-- Put a new entry whose key has the hash `h` in the first free slot that
the hash finds, after all the others. The table has a free slot
(`withRoom`). -/
def add (t : HashTable α) (h : UInt64) (e : α) : HashTable α :=
  match (t.probe h).find? fun i => t.slots[i]?.any HashSlot.isFree with
  | some i => ⟨t.slots.setIfInBounds i (.full h e), t.order ++ [i]⟩
  | none => t

/-- The entries of `t` in a new table of `size` slots, added in the order
of their old slots. They keep the order in which they were first stored. -/
def rebuilt (t : HashTable α) (size : Nat) : HashTable α :=
  let place := fun (new, moved) (slot, i) => match slot with
    | HashSlot.full h e =>
      let new := HashTable.add new h e
      (new, (i, new.order.getLastD 0) :: moved)
    | _ => (new, moved)
  let (new, moved) := t.slots.toList.zipIdx.foldl place (ofSize size, [])
  { new with order := t.order.filterMap (moved.lookup ·) }

/-- The hash of the key of the entry in the slot `i`, if it holds one. -/
def hash? (t : HashTable α) (i : Nat) : Option UInt64 := match t.slots[i]? with
  | some (.full h _) => some h
  | _ => none

/-- One slot of `settled`, `i`, where `w` says for each slot which slot of `t` its entry comes
from, and whether it is settled. The entry goes to the first slot
from its hash on that has no settled entry, and the slot `i` gets what was there: when that is an entry too, it
goes next. Each step settles one entry, so as many steps as there are slots are enough. -/
def settleSlot (t : HashTable α) (i : Nat) : Nat → Array (Option (Nat × Bool)) → Array (Option (Nat × Bool))
  | 0, w => w
  | n + 1, w => match w[i]? with
    | some (some (k, false)) =>
      match (t.hash? k).bind fun h => (t.probe h).find? fun j => !(w[j]?.join.any (·.2)) with
      | some j => settleSlot t i n ((w.setIfInBounds i w[j]?.join).setIfInBounds j (some (k, true)))
      | none => w
    | _ => w

/-- The table `t` without its removed entries, in the same slots: the entries move inside the
table (`settleSlot`), one slot after the other. They keep the order in which they were first stored. -/
def settled (t : HashTable α) : HashTable α :=
  let start := (Array.range t.size).map fun i => (t.hash? i).map fun _ => (i, false)
  let w := (List.range t.size).foldl (fun w i => t.settleSlot i t.size w) start
  ⟨w.map fun e => (e.bind fun (k, _) => t.slots[k]?).getD .free,
    t.order.filterMap fun k => w.findIdx? (·.any (·.1 == k))⟩

/-- The table without the places of removed entries in its order. Only the iterator
that `take_items` gives sees them: it counts them. -/
def packed (t : HashTable α) : HashTable α := { t with order := t.live }

/-- Whether more than half of the places in the order are those of removed entries. -/
def isLoose (t : HashTable α) : Bool := 2 * t.length < t.order.length

/-- The table with room for one more entry. Once 7/8 of
the slots have been used, those of removed entries included, the table
is built again: in the same slots when at most 7/16 of them hold an entry (`settled`),
and otherwise in a new table with twice as many. Before that it only packs an order that is loose.
An operation that may add an entry does this before it looks for the key, even when the key
turns out to be there. -/
def withRoom (t : HashTable α) : HashTable α :=
  let used := t.slots.countP (!·.isFree)
  if 8 * used < 7 * t.size then if t.isLoose then t.packed else t
  else if 16 * t.length ≤ 7 * t.size then t.settled else t.rebuilt (2 * t.size)

/-- Put the entry `e` in place of the one in the slot `i`, whose key equals
its own. Its hash and its place in the order stay. -/
def replace (t : HashTable α) (i : Nat) (e : α) : HashTable α :=
  { t with slots := t.slots.modify i (·.map fun _ => e) }

/-- Take the entry out of the slot `i`, which stays used and keeps its place in the order. -/
def remove (t : HashTable α) (i : Nat) : HashTable α :=
  { t with slots := t.slots.setIfInBounds i .removed }

/-- Take out the entry in the slot `i`, the last one, as `popitem` does. Its place in the
order goes, with those of the removed entries after it. -/
def popped (t : HashTable α) (i : Nat) : HashTable α :=
  { t.remove i with order := t.order.takeWhile (· != i) }

/-- The first place in the order, from the place `k` on, of an entry that is there, or the
number of places when there is none. -/
def nextPlace (t : HashTable α) (k : Nat) : Nat :=
  k + ((t.order.drop k).takeWhile fun i => (t.entry? i).isNone).length

/-- Take out every entry. The number of slots stays, and all are free. -/
def cleared (t : HashTable α) : HashTable α := ofSize t.size

/-- A table with the entries that `f` gives for those of `t`, in the same
slots: a copy of a table keeps its slots, those of removed entries
included. The entries are taken in the order of the slots. -/
def mapSlots {β : Type} {m : Type → Type} [Monad m] (f : α → m β) (t : HashTable α) : m (HashTable β) := do
  let slots ← t.slots.toList.mapM fun
    | .full h e => return .full h (← f e)
    | .removed => return .removed
    | .free => return .free
  return ⟨slots.toArray, t.order⟩

end HashTable

end MojoGrimoire.Core
