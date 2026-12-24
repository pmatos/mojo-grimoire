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
bytes `bytes`, if they are given, and else zeros. A program may only read the
bytes that are given. It is at the address `place`, if that is given, where all
of it is free. Gives its address. -/
def reserve (size : Nat) (bytes : Option ByteArray := none) (place : Option Nat := none) : EvalM Nat := do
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
      entries := book.entries.modify i ({ · with reserved := true }) } })
  let start ← entryStart i
  if let some bytes := bytes then
    let byte (n : UInt8) : Value := .num (.int (.ofInt .uint8 n.toNat))
    let all := (Array.range 256).map fun n => byte n.toUInt8
    let held := Storage.ofList (bytes.toList.map fun b => all[b.toNat]?.getD (byte b))
    writeRef home (.list (held.pushMany (size - bytes.size) (byte 0)) size)
    let ty : Ty := .array (.num (.int .uint8)) size
    modify fun m => { m with book := { m.book with
      entries := m.book.entries.modify i ({ · with ty }), arrays := m.book.arrays.insert home.loc ty
      readOnly := home.loc :: m.book.readOnly } }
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

/-- Makes the bytes from `low` on and before `high` what they were at first, in
memory that a program asked for. -/
def clear (low high : Nat) : EvalM Unit := do
  for (i, e) in (← get).book.within low high do
    if e.block then throw (.outside "advice to the system about memory of `malloc`")
    if e.ty == .unknown || (← get).book.readOnly.contains e.home.loc then pure ()
    else if low ≤ e.start && e.start + e.size ≤ high then
      -- All of it is as it was at first.
      modify fun m => { m with book := { m.book with entries := m.book.entries.set! i { e with ty := .unknown } } }
    else
      let book := (← get).book
      let some pieces := book.numbersIn low low (min high (e.start + e.size)) partDepth [] e.ty e.start
        | throw (.outside "making memory that holds no numbers zero")
      let some v := (← get).store[e.home.loc]? | stuck "no such location"
      let some v := pieces.foldlM (init := v) fun v p => do
          let bits ← (← v.get p.steps).bits?
          v.set p.steps (← Value.ofBits p.ty (withBytes bits p.skip p.count 0))
        | throw (.outside "making memory that holds no numbers zero")
      writeRef e.home v

end MojoGrimoire.Interp
