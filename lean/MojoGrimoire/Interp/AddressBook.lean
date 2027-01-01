import Std.Data.HashMap
import MojoGrimoire.Core.TypeLayout
import MojoGrimoire.Check.PointerConvert
import MojoGrimoire.Parse.Niches
import MojoGrimoire.Interp.Value

/-!
The address book (#1903): which address belongs to which place.

A value has no address until the program asks for one. Then the memory that
holds it gets an entry: where it starts, how many bytes it has, the type of
what lies there, and the place in the store. That memory is a whole variable,
or the buffer with the elements of a list, which keeps its address when the
list moves. An address is never used twice, and there is a gap after each
entry, so that no address past the end of one falls into another.

A program may also ask the system for memory at an address that it chooses
(`addAt`). The addresses that the model gives start far above those that
programs choose, so that the two do not meet. The entries have numbers in the
order in which they were made, and `order` has the numbers in the order of the
addresses, each with the address from which on it is the one to look at, so that
the entry of an address is found by bisection. An entry is there twice when new
memory lies between two parts of it.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- What memory of the system holds after a program says that it does not need its pages:
zeros; what it held, when others may share it; or again the bytes of a file, which are
not kept here. -/
inductive Clearing where
  | zeros
  | kept
  | file
  deriving DecidableEq

/-- Memory that has an address. `ty` is the type of what lies in it, and for
a buffer that of an array of as many elements as it has room for. `home` is
where the value is, and for a buffer where its list was last seen. `gone`
holds once the memory was given back. `reserved` memory is what a program asked
the system for: it can be given back in parts, `gaps`, each from an address on
and before another one, and its type is `unknown` until it is used. A `block` is
memory of C's `malloc`, and one that is `vacant` holds no values at first
rather than zero bytes. `clears` says what advice to drop the pages does. A value that a
program put into the memory of another entry (`placed`) lies `inside` that one. -/
structure AddressEntry where
  start : Nat
  size : Nat
  ty : Ty
  home : Ref
  buffer : Bool
  gone : Bool := false
  reserved : Bool := false
  gaps : List (Nat × Nat) := []
  block : Bool := false
  vacant : Bool := false
  clears : Clearing := .zeros
  inside : Option Nat := none

/-- The first address that a value gets, as systems keep the memory of a program
far from its start. -/
def firstAddress : Nat := 2 ^ 45

/-- The entries, where they are in the order of the addresses, the first free
address, the entry of each location that has one, the types of the locations that hold an
array, whose value looks like that of a list, the entries of the texts in each
location, the locations that hold memory which a program may only read,
the layouts of the structs of the program, and whether it has a type for the number of a file. -/
structure AddressBook where
  entries : Array AddressEntry := #[]
  order : Array (Nat × Nat) := #[]
  free : Nat := firstAddress
  places : Std.HashMap Nat Nat := {}
  arrays : Std.HashMap Nat Ty := {}
  texts : Std.HashMap Nat (List (List Step × Nat)) := {}
  readOnly : List Nat := []
  structs : List StructDecl := []
  layouts : Thunk (List (Name × TypeLayout)) := Thunk.pure []
  descriptors : Thunk Bool := Thunk.pure false

namespace AddressBook

/-- The book of a program with the structs `structs` and their decorators,
before it runs. -/
def ofStructs (structs : List StructDecl) (decorators : List (Name × List Decorator) := []) : AddressBook :=
  { structs, layouts := Thunk.mk fun _ => structLayouts structs decorators
    descriptors := Thunk.mk fun _ => structs.any holdsDescriptor }

/-- The bytes between one value of the type `t` and the next in an array. -/
def stride (book : AddressBook) (t : Ty) : Option Nat :=
  (typeLayout book.layouts.get t).map (·.layout.size)

/-- What the address of a value of the type `t` is a multiple of. -/
def alignment (book : AddressBook) (t : Ty) : Option Nat :=
  (typeLayout book.layouts.get t).map (·.layout.alignment.bytes)

/-- Where the field `f` of the struct `s` starts in it, and the type of what
lies there. What an optional value or a `Variant` may hold lies in it, as one element. -/
def field (book : AddressBook) (s f : Name) : Option (Nat × Ty) := do
  let sd ← book.structs.find? (·.name == heldStruct s)
  let (_, t) ← sd.fields.find? (·.1 == f)
  if isOptionalName s && f == heldField || isVariantName s && f.startsWith heldPrefix then return (0, .array (heldBy f t) 1)
  return (← fieldStart book.layouts.get sd f, t)

/-- The book with an entry for `size` bytes of the type `ty` at `home`, and the
number of the entry. Each starts at a multiple of 64, or of the alignment of
the type where that is more. -/
def add (book : AddressBook) (ty : Ty) (size : Nat) (home : Ref) (buffer : Bool) :
    AddressBook × Nat :=
  let start := (Alignment.mk (max 64 ((book.alignment ty).getD 1)).log2).roundUp book.free
  ({ book with
     entries := book.entries.push { start, size, ty, home, buffer }
     order := book.order.push (start, book.entries.size)
     free := (start + size) / 64 * 64 + 128 }, book.entries.size)

/-- Where in the order of the addresses the last entry is, from `lo` and before
`lo + n`, that starts at `address` or before it. -/
def bisect (book : AddressBook) (address : Nat) (lo : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    let half := n / 2
    if (book.order[lo + half]?).any (·.1 ≤ address) then
      (book.bisect address (lo + half + 1) (n - half)).orElse fun _ => some (lo + half)
    else book.bisect address lo half
termination_by n => n
decreasing_by all_goals omega

/-- The number of the entry that has `address`, or that ends there. -/
def find (book : AddressBook) (address : Nat) : Option Nat := do
  let (_, i) ← book.order[← book.bisect address 0 book.order.size]?
  let e ← book.entries[i]?
  guard (address ≤ e.start + e.size)
  return i

/-- The entries with a byte from `low` on and before `high`, with their
numbers, but for memory that was given back. -/
def within (book : AddressBook) (low high : Nat) : List (Nat × AddressEntry) :=
  let first := (book.bisect low 0 book.order.size).getD 0
  let stop := ((book.bisect (high - 1) 0 book.order.size).map (· + 1)).getD 0
  let numbers := ((List.range (stop - first)).filterMap (book.order[first + ·]?)).map (·.2)
  numbers.eraseDups.filterMap fun i => do
    let e ← book.entries[i]?
    guard (low < e.start + e.size && !e.gone)
    return (i, e)

/-- The book with an entry as `add` makes it, but at the address `start`, from
which on `size` bytes are free, and its number. -/
def addAt (book : AddressBook) (start : Nat) (ty : Ty) (size : Nat) (home : Ref) : AddressBook × Nat :=
  let i := book.entries.size
  let stop := start + size
  let before := book.order.filter (·.1 < stop)
  -- Memory on both sides of the new one goes on after it.
  let around := before.filter fun (_, k) => (book.entries[k]?).any fun e => !e.gone && stop < e.start + e.size
  let after := book.order.filter (stop ≤ ·.1)
  let goesOn := if after.any (·.1 == stop) then #[] else around.back?.toArray.map fun (_, k) => (stop, k)
  ({ book with
     entries := book.entries.push { start, size, ty, home, buffer := false }
     order := before.filter (·.1 < start) ++ #[(start, i)] ++ goesOn ++ after }, i)

/-- The type `t` without the origins of its pointers, which change nothing in
memory. -/
def plainTy (t : Ty) : Ty := if holdsPointer t then mapOrigins (fun _ _ => (.changing, .untracked)) t else t

/-- The path from a value of the type `ty` to the part of the type `wanted`
that starts `offset` bytes after it, the outermost if there are several. A
struct and its first field start at one address, and the type tells them
apart. The search goes at most `fuel` levels down. -/
def pathTo (book : AddressBook) (wanted : Ty) : Nat → Ty → Nat → Option (List Step)
  | 0, _, _ => none
  | fuel + 1, ty, offset =>
    if offset == 0 && plainTy ty == wanted then some [] else
    match ty with
    | .array t _ => do
      let size ← book.stride t
      let i := if size == 0 then 0 else offset / size
      return .elem i :: (← book.pathTo wanted fuel t (offset - i * size))
    | .struct s => do
      let sd ← book.structs.find? (·.name == heldStruct s)
      sd.fields.findSome? fun (f, _) => do
        let (start, t) ← book.field s f
        guard (start ≤ offset)
        guard (offset < start + (← book.stride t) || offset == start)
        return .field f :: (← book.pathTo wanted fuel t (offset - start))
    | _ => none

/-- Where the number of 4 bytes starts that is -1 when the optional value that `sd` declares is empty, if it has one. -/
def nicheStart (book : AddressBook) (sd : StructDecl) : Option Nat := do
  let (f, t) ← sd.fields.head?
  let ty := heldBy f t
  let fields ← Parse.nicheOf? book.structs book.layouts 64 ty
  let (start, _) ← fields.foldlM (init := (0, ty)) fun (start, ty) f => do
    let .struct s := ty | none
    let (offset, t) ← book.field s f
    return (start + offset, t)
  return start

/-- The bytes of the numbers of a value of the type `ty`, which starts at
`start`, that lie from `low` and before `high`. The window starts at `base`,
and `path` leads to the value, its last step first. There are none to give
where a list, a text or a pointer lies. The search goes at most `fuel` levels
down. -/
def numbersIn (book : AddressBook) (base low high : Nat) :
    Nat → List (Name ⊕ Nat) → Ty → Nat → Option (List WindowPiece)
  | 0, _, _, _ => none
  | fuel + 1, path, ty, start => do
    let size ← book.stride ty
    if start + size ≤ low || high ≤ start then return []
    match ty with
    | .num _ | .bool =>
      let from_ := max start low
      return [{ path := path.reverse, ty, skip := from_ - start, count := min (start + size) high - from_,
                at_ := from_ - base }]
    | .array t _ => do
      let size ← book.stride t
      if size == 0 then return []
      let first := (low - start) / size
      let last := (min high (start + (← book.stride ty)) - 1 - start) / size
      let parts ← (List.range (last + 1 - first)).mapM fun k =>
        book.numbersIn base low high fuel (.inr (first + k) :: path) t (start + (first + k) * size)
      return parts.flatten
    | .struct s => do
      let sd ← book.structs.find? (·.name == heldStruct s)
      if isOptionalName s && (book.nicheStart sd).isNone then none
      let parts ← sd.fields.mapM fun (f, _) => do
        let (offset, t) ← book.field s f
        book.numbersIn base low high fuel (.inl f :: path) t (start + offset)
      return parts.flatten
    | _ => none

/-- The steps that make a value of the type `ty` of the bytes from `at_` in a
window: a number, or a struct or an array of such values. -/
def partsOf (book : AddressBook) : Nat → Ty → Nat → Option (List WindowPart)
  | 0, _, _ => none
  | fuel + 1, ty, at_ => match ty with
    | .num _ | .bool => some [.number at_ ty]
    | .array t n => do
      let size ← book.stride t
      let parts ← (List.range n).mapM fun i => book.partsOf fuel t (at_ + i * size)
      return parts.flatten ++ [.array n]
    | .struct s => do
      let sd ← book.structs.find? (·.name == heldStruct s)
      if isOptionalName s then
        let niche ← book.nicheStart sd
        let (f, t) ← sd.fields.head?
        return (← book.partsOf fuel (heldBy f t) at_) ++ [.held (at_ + niche), .struct s [f]]
      let parts ← sd.fields.mapM fun (f, _) => do
        let (offset, t) ← book.field s f
        book.partsOf fuel t (at_ + offset)
      return parts.flatten ++ [.struct s (sd.fields.map (·.1))]
    | _ => none

/-- The window that shows the bytes from `offset` in a value of the type `ty`
as a value of the type `wanted`. -/
def window (book : AddressBook) (wanted ty : Ty) (fuel offset : Nat) : Option Window := do
  let parts ← book.partsOf fuel wanted 0
  let shown := parts.filterMap fun
    | .number k t => some (offset + k, offset + k + (numberLayout (numberType t)).size)
    | _ => none
  let pieces ← shown.mapM fun (low, high) => book.numbersIn offset low high fuel [] ty 0
  let pieces := pieces.flatten
  let full := (pieces.map (·.count)).sum == (shown.map fun (low, high) => high - low).sum
  return { offset, ty := wanted, pieces, parts, full }

end AddressBook

/-- Whether a value like `v` may hold a list, as far as `v` tells. -/
def Value.mayHoldList : Nat → Value → Bool
  | 0, _ => true
  | fuel + 1, v => match v with
    | .struct _ fs => fs.any fun (_, w) => Value.mayHoldList fuel w
    | .list .. | .uninit => true
    | _ => false

/-- A copy of the value `v`, at most `fuel` levels down: its lists have memory of
their own, whose address no one has asked for. -/
def Value.apart : Nat → Value → Value
  | 0, v => v
  | fuel + 1, v => match v with
    | .struct s fs => .struct s (fs.map fun (f, w) => (f, Value.apart fuel w))
    | .list es cap =>
      -- The elements of one list are of one type.
      if es.length == 0 || !(es.elem 0).mayHoldList fuel then .list { es with buffer := 0 } cap
      else .list (.ofList (es.toList.map (Value.apart fuel))) cap
    | v => v

/-- The path to the list in the value `v` whose elements are in the buffer
`id`, at most `fuel` levels down. -/
def Value.bufferPath (id : Nat) : Nat → Value → Option (List Step)
  | 0, _ => Option.none
  | fuel + 1, v => match v with
    | .struct _ fs => fs.findSome? fun (f, w) => (Value.bufferPath id fuel w).map (.field f :: ·)
    | .list es _ =>
      if es.buffer == id then some [] else
      -- The elements of one list are of one type.
      if es.length == 0 || !(es.elem 0).mayHoldList fuel then Option.none else
      (List.range es.length).findSome? fun i =>
        (Value.bufferPath id fuel (es.elem i)).map (.elem i :: ·)
    | _ => Option.none

end MojoGrimoire.Interp
