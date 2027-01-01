import MojoGrimoire.Interp.Machine
import MojoGrimoire.Interp.MissingValues
import MojoGrimoire.Interp.PlacedValues
import MojoGrimoire.Print.Type

/-!
From a place to its address, and back (#1903).

A place gets an address when a program first asks for it
(`MojoGrimoire.Interp.AddressBook`). The address of a part is that of the
whole plus its offset, and an element of a list lies in the list's buffer. To
use an address, the model looks up the memory that it falls in, and then the
part of the wanted type that starts there. An address at which no value is
stops the run, for a write too (ADR-2026-12-23-0624).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- How deep types and values nest where the model looks for a part. -/
def partDepth : Nat := 64

/-- Does `act`, a change of how the machine keeps memory that leaves what the program finds
there as it is. So it is no access of the thread that runs. -/
def unnoted (act : StepM Unit) : EvalM Unit := do
  let races ← modifyGet fun m => (m.threads.races, { m with threads := { m.threads with races := none } })
  act
  modify fun m => { m with threads := { m.threads with races } }

/-- The size of a value of the type `t` in an array. -/
def strideOf (t : Ty) : EvalM Nat := do
  let some n := (← get).book.stride t
    | throw (.outside s!"the size of a value of type {Print.tyText t}")
  pure n

/-- The address that the entry with the number `i` starts at. -/
def entryStart (i : Nat) : EvalM Nat := do
  let some e := (← get).book.entries[i]? | stuck "no such entry of the address book"
  pure e.start

/-- The number of a new entry for a value of the type `ty` at `home`. -/
def newEntry (ty : Ty) (home : Ref) (buffer := false) : EvalM Nat := do
  let size ← strideOf ty
  modifyGet fun m =>
    let (book, i) := m.book.add ty size home buffer
    (i, { m with book })

/-- The address of the location `loc`, which holds a value of the type `ty`. -/
def locationStart (loc : Nat) (ty : Ty) : EvalM Nat := do
  if let some i := (← get).book.places[loc]? then return ← entryStart i
  let i ← newEntry ty ⟨loc, []⟩
  modify fun m => { m with book := { m.book with places := m.book.places.insert loc i } }
  noteReachable loc
  entryStart i

/-- The address of the first element of the list `es` at `r`, of the type
`t`. An entry's number is one less than the number that the list holds. -/
def bufferStart (r : Ref) (t : Ty) (es : Storage Value) (cap : Nat) : EvalM Nat := do
  if es.buffer != 0 then return ← entryStart (es.buffer - 1)
  let i ← newEntry (.array t cap) r true
  unnoted (writeRef r (.list { es with buffer := i + 1 } cap))
  entryStart i

/-- The address of the first byte of the text `text` at `r`. Its bytes stay
there as long as the text does, with room for `text` and a zero byte. -/
def textStart (r : Ref) (text : String) : EvalM Nat := do
  let known := ((← get).book.texts[r.loc]?).getD []
  let size := text.utf8ByteSize + 1
  if let some i := known.lookup r.path then
    if ((← get).book.entries[i]?).any (size ≤ ·.size) then return ← entryStart i
  let i ← newEntry (.array (.num (.int .uint8)) size) r
  modify fun m => { m with book := { m.book with
    texts := m.book.texts.insert r.loc ((r.path, i) :: known.filter (·.1 != r.path)) } }
  entryStart i

/-- A copy of the value `v`, whose lists have memory of their own. It costs
nothing before the program asks for an address. -/
def ownMemory (v : Value) : EvalM Value := do
  pure (if (← get).book.entries.isEmpty then v else v.apart partDepth)

/-- The type of the value `v` at a location, as far as the value tells. -/
def rootType (loc : Nat) (v : Value) : EvalM Ty := do
  match v with
  | .struct s _ => pure (.struct s)
  | .list .. => match (← get).book.arrays[loc]? with
    | some t => pure t
    | none => pure (.list .unknown)
  | .string _ => pure .string
  | _ => stuck "a part of a value that has none"

/-- The address of the part of the type `wanted` that `path` leads to, from
the part `at_` of the type `ty`, which starts `start` gives. -/
def partAddress (wanted : Ty) (at_ : Ref) (ty : Ty) (start : EvalM Nat) : List Step → EvalM Nat
  | [] => start
  | .field f :: path => do
    let .struct s := ty | stuck "a field of a value that is no struct"
    let some (offset, t) := (← get).book.field s f
      | throw (.outside s!"the place of the field {f} in {s}")
    let next := { at_ with path := at_.path ++ [.field f] }
    partAddress wanted next t (do pure ((← start) + offset)) path
  | .elem i :: path => do
    let next := { at_ with path := at_.path ++ [.elem i] }
    match ty with
    | .array t _ => partAddress wanted next t (do pure ((← start) + i * (← strideOf t))) path
    | .list t => do
      let t := if t == .unknown && path.isEmpty then wanted else t
      let .list es cap ← inspectRef at_ | stuck "an element of a value that is no list"
      partAddress wanted next t (do pure ((← bufferStart at_ t es cap) + i * (← strideOf t))) path
    | .string => do
      let .string text ← inspectRef at_ | stuck "a byte of a value that is no text"
      partAddress wanted next (.num (.int .uint8)) (do pure ((← textStart at_ text) + i)) path
    | _ => stuck "an element of a value that has none"
  | .bytes w :: path => do
    let next := { at_ with path := at_.path ++ [.bytes w] }
    -- The bytes of a list are those of its elements.
    let start := match ty with
      | .list t => do
        let .list es cap ← inspectRef at_ | stuck "the bytes of a value that is no list"
        bufferStart at_ t es cap
      | _ => start
    partAddress wanted next w.ty (do pure ((← start) + w.offset)) path
  | .listLength _ :: _ => throw (.outside "the address of the length of a list")

/-- The address of the value of the type `t` at `r`. -/
def addressOf (t : Ty) (r : Ref) : EvalM Nat := do
  if r.path.isEmpty then return ← locationStart r.loc t
  let some v := (← get).store[r.loc]? | stuck "no such location"
  let ty ← rootType r.loc v
  partAddress t ⟨r.loc, []⟩ ty (locationStart r.loc ty) r.path

/-- Where the list whose elements are in the buffer with the entry `i` is
now: where it was last seen, or else in the newest location that holds it. -/
def bufferHome (i : Nat) (e : AddressEntry) : EvalM (Option Ref) := do
  let store := (← get).store
  let here (r : Ref) : Bool := match store[r.loc]?.bind (·.get r.path) with
    | some (.list es _) => es.buffer == i + 1
    | _ => false
  if here e.home then return some e.home
  let found := (List.range store.size).findSome? fun k =>
    let loc := store.size - 1 - k
    store[loc]?.bind fun v => (v.bufferPath (i + 1) partDepth).map (⟨loc, ·⟩)
  let e := match found with
    | some r => { e with home := r }
    | none => { e with gone := true }
  modify fun m => { m with book := { m.book with entries := m.book.entries.set! i e } }
  pure found

/-- Stops the run: a program used `address`, where there is no value. -/
def noValue {α : Type} (address : Nat) (what : String) : EvalM α := fail (.noValueAt address what)

/-- The value of the type `t` that zero bytes make. There is none to give for
an optional value, and none for a list or a text. -/
def zeroOf (book : AddressBook) : Nat → Ty → Option Value
  | 0, _ => none
  | fuel + 1, t => match t with
    | .num _ | .bool => Value.ofBits t 0
    | .listIter _ (.pointer ..) => some (.pointer (.address 0))
    | .array t n => do pure (.list (Storage.empty.pushMany n (← zeroOf book fuel t)) n)
    | .struct s => do
      if isOptionalName s then none
      let sd ← book.structs.find? (·.name == heldStruct s)
      let fields ← sd.fields.mapM fun (f, t) => do pure (f, ← zeroOf book fuel t)
      return .struct s fields
    | _ => none

/-- Gives the entry `i`, of memory that no one has used, the type `t`, which
is used `offset` bytes after its start, or that of its elements for an array.
Where no value of that type lies in a row of them, it holds bytes. -/
def settleReserved (i : Nat) (e : AddressEntry) (t : Ty) (offset : Nat) : EvalM AddressEntry := do
  let t := elementOf t
  let size ← strideOf t
  let t := if size == 0 || offset % size != 0 then .num (.int .uint8) else t
  let count := e.size / (← strideOf t)
  -- Memory that holds no value yet can still be written to.
  let zero := (zeroOf (← get).book partDepth t).getD .uninit
  let first := if e.vacant then zero.blank else zero
  unnoted (writeRef e.home (.list (Storage.empty.pushMany count first) count))
  let e := { e with ty := .array t count }
  modify fun m => { m with book := { m.book with
    entries := m.book.entries.set! i e, arrays := m.book.arrays.insert e.home.loc e.ty } }
  pure e
where
  /-- The type of the elements of the arrays that `t` is made of. -/
  elementOf : Ty → Ty
    | .array t _ => elementOf t
    | t => t

/-- The value in the memory of the entry `i`, and where it is, if it is still there. -/
def heldIn (i : Nat) (e : AddressEntry) : EvalM (Option (Ref × Value)) := do
  if e.gone then return none
  let some r ← if e.buffer then bufferHome i e else pure (some e.home) | return none
  pure (((← get).store[r.loc]?.bind (·.get r.path)).map (r, ·))

/-- Stops the run when the memory of the entry `i` is gone, in which the value `e` lies, or
when its bytes were written to since `e` was put there. -/
def checkAround (i : Nat) (e : AddressEntry) : EvalM Unit := do
  let some around := (← get).book.entries[i]? | stuck "no such entry of the address book"
  let some (_, v) ← heldIn i around | noValue e.start "the memory around it is gone"
  -- Only an address leads into the memory that the system gave.
  if around.reserved && !around.block then return
  if v.empty then noValue e.start "the memory around it is gone"
  unless (← get).book.lacksBytes around v e.start (e.start + e.size) do
    throw (.outside "a value some of whose bytes were written to")

/-- Notes a write to the numbers of the value at `r`, of the type `ty`, that have a byte from `low` on and
before `high`, or to all of the value when its bytes are not all known. -/
def noteBytes (r : Ref) (ty : Ty) (low high : Nat) : EvalM Unit := do
  if (← get).threads.races.isNone then return
  match (← get).book.numbersIn low low high partDepth [] ty 0 with
  | some ps => for p in ps do noteAccess { r with path := r.path ++ p.steps } .write
  | none => noteAccess r .write

/-- Makes a place for a value of the type `t`, of `size` bytes, at `address` in the memory of
the entry `i`, which has no part of that type there and whose bytes cannot show it. The memory around
these bytes stays as it is, so another thread may use it meanwhile. -/
def makePlace (i : Nat) (e : AddressEntry) (t : Ty) (address size : Nat) : EvalM Ref := do
  if e.ty != .unknown then
    let some (r, v) ← heldIn i e | noValue address "no memory"
    let some v := (← get).book.withoutBytes e v address (address + size)
      | throw (.outside s!"writing a {Print.tyText t} into {Print.tyText e.ty}")
    unnoted (writeRef r v)
    noteBytes r e.ty (address - e.start) (address - e.start + size)
  let home ← alloc .uninit
  noteReachable home.loc
  modify fun m =>
    let book := (m.book.placed i address t size home).1
    { m with book := if t matches .array .. then { book with arrays := book.arrays.insert home.loc t } else book }
  pure home

/-- The place of the value of the type `t` at `address`. In a block of `malloc`
it may hold no value yet, which only a read of it finds. With `vacant`, memory
that a value may be written to will do. -/
def placeAt (t : Ty) (address : Nat) (vacant := false) : EvalM Ref := do
  let some i := (← get).book.find address | noValue address "no memory"
  let some e := (← get).book.entries[i]? | noValue address "no memory"
  let was := if e.block && !e.gone then "no value yet" else s!"the {Print.tyText e.ty} there is gone"
  if e.gone then noValue address was
  let offset := address - e.start
  let size ← strideOf t
  if e.gaps.any fun (low, high) => low < address + size && address < high then
    if (← get).book.holdsPlaced i address (address + size) then
      throw (.outside "the bytes of a value that was put into raw memory")
    noValue address "no memory"
  if e.size < offset + size then noValue address "too little memory"
  if let some around := e.inside then checkAround around e
  -- Zero bytes make no value of some types, so memory that no one used is not all of such a type.
  if vacant && size != 0 && e.ty == .unknown && !e.block && (zeroOf (← get).book partDepth t).isNone then
    return ← makePlace i e t address size
  let e ← if e.ty == .unknown then settleReserved i e t offset else pure e
  let book := (← get).book
  let path ← match book.pathTo (AddressBook.plainTy t) partDepth e.ty offset with
    | some path => pure path
    | none => do
      let some w := book.window t e.ty partDepth offset
        | if vacant && size != 0 then return ← makePlace i e t address size
          throw (.outside s!"reading {Print.tyText e.ty} as {Print.tyText t}")
      pure [.bytes w]
  let home ← if e.buffer then bufferHome i e else pure (some e.home)
  let some home := home | noValue address was
  let r : Ref := { home with path := home.path ++ path }
  if (← get).store[r.loc]?.isNone then stuck "no such location"
  let some w ← partAt r | if vacant && r.throughBytes then return r else noValue address was
  -- Memory from `alloc` and `malloc` and the elements of a list may hold no value yet, and
  -- some bytes belong to no number. What stands for a missing value (`unsetOf`) has its place.
  let mayLack := vacant || e.block || e.buffer || r.path.getLast?.any (fun s => s matches .bytes { full := false, .. }) || (← inMemory r)
  if w.empty && !w.settled && !mayLack then noValue address was else pure r

end MojoGrimoire.Interp
