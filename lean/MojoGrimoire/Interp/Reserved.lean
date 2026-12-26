import MojoGrimoire.Interp.Address

/-!
Memory that a program asks the system for (#1903, #1907).

It comes in pages of zero bytes, or of the bytes of a file, and has no type.
The first use of an address in it gives it one: all of it then holds values of
the type that is read or written there, each of zero bytes. They share one
block (`Storage.pushMany`), so that memory that is never touched costs nothing.
A use at another type goes through the bytes.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The bytes of a page. -/
def pageSize : Nat := 4096

/-- The first multiple of a page's size from `n` on. -/
def pageEnd (n : Nat) : Nat := (n + (pageSize - 1)) / pageSize * pageSize

/-- New memory of `size` bytes, a multiple of a page's size, which holds the
bytes `bytes`, if they are given, and else zeros. A program may only read memory whose bytes are
given, unless `writable` holds. It is at the address `place`, if that is given, where all
of it is free. Gives its address. -/
def reserve (size : Nat) (bytes : Option ByteArray := none) (place : Option Nat := none)
    (writable := false) (clears : Clearing := .zeros) : EvalM Nat := do
  let home ← alloc .uninit
  let i ← modifyGet fun m =>
    let (book, i) := match place with
      | some start => m.book.addAt start .unknown size home
      | none =>
        let (book, i) := { m.book with free := pageEnd m.book.free }.add .unknown size home false
        -- No value shares a page with memory that can be given back.
        ({ book with free := pageEnd book.free }, i)
    (i, { m with book := { book with
      places := book.places.insert home.loc i
      entries := book.entries.modify i ({ · with reserved := true, clears }) } })
  let start ← entryStart i
  if let some bytes := bytes then
    let byte (n : UInt8) : Value := .num (.int (.ofInt .uint8 n.toNat))
    let all := (Array.range 256).map fun n => byte n.toUInt8
    let held := Storage.ofList (bytes.toList.map fun b => all[b.toNat]?.getD (byte b))
    writeRef home (.list (held.pushMany (size - bytes.size) (byte 0)) size)
    let ty : Ty := .array (.num (.int .uint8)) size
    modify fun m => { m with book := { m.book with
      entries := m.book.entries.modify i ({ · with ty }), arrays := m.book.arrays.insert home.loc ty
      readOnly := if writable then m.book.readOnly else home.loc :: m.book.readOnly } }
  pure start

/-- The parts of the memory from `low` on and before `high` that are not among
`used`, each from an address on and before another one. -/
def freeParts (low high : Nat) (used : List (Nat × Nat)) : List (Nat × Nat) :=
  used.foldl (init := [(low, high)]) fun parts (a, b) =>
    (parts.flatMap fun (c, d) => [(c, min d a), (max c b, d)]).filter fun (c, d) => c < d

/-- What of the memory from `low` on and before `high` is not in use. -/
def unusedParts (low high : Nat) : EvalM (List (Nat × Nat)) := do
  pure (((← get).book.within low high).foldl (init := [(low, high)]) fun parts (_, e) =>
    let held := freeParts e.start (e.start + e.size) e.gaps
    parts.flatMap fun (c, d) => freeParts c d held)

/-- Whether the bytes from `low` on and before `high` are all in memory that a
program asked for and did not give back. A program that names memory of its
values there leaves the subset. -/
def isReserved (low high : Nat) : EvalM Bool := do
  if ((← get).book.within low high).any fun (_, e) => !e.reserved || e.block then
    throw (.outside "a request to the system about the memory of a value")
  pure (← unusedParts low high).isEmpty

/-- Gives the memory from `low` on and before `high` back, both the start of a
page. -/
def release (low high : Nat) : EvalM Unit := do
  for (i, e) in (← get).book.within low high do
    if !e.reserved || e.block then throw (.outside "giving back the memory of a value")
    let whole := low ≤ e.start && e.start + e.size ≤ high
    if whole then modify fun m => { m with store := m.store.set! e.home.loc .uninit }
    let e := if whole then { e with gone := true } else { e with gaps := (low, high) :: e.gaps }
    modify fun m => { m with book := { m.book with entries := m.book.entries.set! i e } }

/-- Makes the numbers in the bytes from `low` on and before `high` of the value
`v` zero, whose entry is `e`: all of a number, or the bytes of it that lie
there. -/
def zeroNumbers (book : AddressBook) (e : AddressEntry) (low high : Nat) (v : Value) : Option Value := do
  if high ≤ low then return v
  (← book.numbersIn low low high partDepth [] e.ty e.start).foldlM (init := v) fun v p => do
    let bits ← (← v.get p.steps).bits?
    v.set p.steps (← Value.ofBits p.ty (withBytes bits p.skip p.count 0))

/-- The same for a value that holds more than numbers. The elements of an
array that lie there as a whole get one new value, which they share, so that a
program can empty much memory that it hardly used. -/
def zeroBytes (book : AddressBook) (e : AddressEntry) (low high : Nat) (v : Value) : Option Value := do
  let .array t _ := e.ty | zeroNumbers book e low high v
  let .list es n := v | none
  let size ← book.stride t
  let some zero := if size == 0 then none else zeroOf book partDepth t | zeroNumbers book e low high v
  -- The whole elements are those from `first` on and before `last`.
  let first := (low - e.start + (size - 1)) / size
  let last := min es.length ((high - e.start) / size)
  if last ≤ first then zeroNumbers book e low high v else
  let v ← zeroNumbers book e low (e.start + first * size) (.list (es.setMany first (last - first) zero) n)
  zeroNumbers book e (e.start + last * size) high v

/-- Makes the bytes from `low` on and before `high` what they were at first, in
memory that a program asked for. -/
def clear (low high : Nat) : EvalM Unit := do
  for (i, e) in (← get).book.within low high do
    if e.block then throw (.outside "advice to the system about memory of `malloc`")
    if e.ty == .unknown || e.clears == .kept || (← get).book.readOnly.contains e.home.loc then pure ()
    else if e.clears == .file then throw (.outside "reading the bytes of a file into memory again")
    else if low ≤ e.start && e.start + e.size ≤ high then
      -- All of it is as it was at first.
      modify fun m => { m with book := { m.book with entries := m.book.entries.set! i { e with ty := .unknown } } }
    else
      let some v := (← get).store[e.home.loc]? | stuck "no such location"
      let some v := zeroBytes (← get).book e (max low e.start) (min high (e.start + e.size)) v
        | throw (.outside "making memory that holds no numbers zero")
      writeRef e.home v

end MojoGrimoire.Interp
