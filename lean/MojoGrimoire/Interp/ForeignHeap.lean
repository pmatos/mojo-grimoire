import MojoGrimoire.Interp.ForeignResult

/-!
The memory of C's `malloc` and its like (#2086).

A block has an entry in the address book, as memory from the system has
(`MojoGrimoire.Interp.reserve`), and the first use of an address in it gives it
the type of its values. It holds none until the program writes one there, so a
program that reads what it never wrote stops with an error of the model's own,
and so does one that reads a block that it gave back.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The number of the error of memory that cannot be had. -/
def memoryError : Int := 12

/-- How many bytes of memory a program can have. -/
def mostMemory : Int := 2 ^ 40

/-- A new block of `n` bytes whose address is a multiple of `multiple`, and that
address: zero bytes with `zeros`, and else no values yet. More than there can be
gives the address 0. -/
def newBlock (n : Int) (multiple : Nat := 16) (zeros := false) : EvalM Nat := do
  if n < 0 || n ≥ 2 ^ 47 then
    noteError memoryError
    return 0
  if n > mostMemory then throw (.outside s!"{n} bytes of memory")
  let home ← alloc .uninit
  let i ← modifyGet fun m =>
    let book := { m.book with free := (m.book.free + (multiple - 1)) / multiple * multiple }
    let (book, i) := book.add .unknown n.toNat home false
    (i, { m with book := { book with
      places := book.places.insert home.loc i
      entries := book.entries.modify i ({ · with reserved := true, block := true, vacant := !zeros }) } })
  entryStart i

/-- The block that starts at `address`, with the number of its entry. -/
def blockAt (address : Nat) : EvalM (Nat × AddressEntry) := do
  let book := (← get).book
  let some i := book.find address | throw (.outside "giving back an address that is none of `malloc`")
  let some e := book.entries[i]? | throw (.outside "giving back an address that is none of `malloc`")
  if !e.block || e.start != address then throw (.outside "giving back an address that is none of `malloc`")
  if e.gone then throw (.outside "giving back memory that is given back already")
  pure (i, e)

/-- `free(at)`. -/
def freeBlock (address : Nat) : EvalM Unit := do
  if address == 0 then return
  let (i, e) ← blockAt address
  modify fun m => { m with
    store := m.store.set! e.home.loc .uninit
    book := { m.book with entries := m.book.entries.set! i { e with gone := true } } }

/-- `realloc(at, n)`: a new block with the values of the one at `address`, as
many as fit, which is given back. -/
def resizeBlock (address : Nat) (n : Int) : EvalM Nat := do
  if address == 0 then return ← newBlock n
  let (_, e) ← blockAt address
  if n == 0 then
    freeBlock address
    return 0
  let new ← newBlock n
  if new == 0 then return 0
  if let .array t _ := e.ty then
    let size ← strideOf t
    if n.toNat % size != 0 then throw (.outside "a new size of memory that cuts a value")
    let some (.list es _) := (← get).store[e.home.loc]? | stuck "a block of memory with no values"
    let i ← placeAt t new (vacant := true)
    let some (.list blank cap) := (← get).store[i.loc]? | stuck "a block of memory with no values"
    let kept := (List.range (min es.length blank.length)).foldl (fun made k => made.set k (es.elem k)) blank
    writeRef ⟨i.loc, []⟩ (.list kept cap)
  freeBlock address
  pure new

/-- What the functions of this file take. -/
def heapFunctions : List (Name × List IntKind) :=
  [("malloc", [.uint64]), ("calloc", [.uint64, .uint64]), ("realloc", [.uint64, .uint64]), ("free", [.uint64]),
   ("aligned_alloc", [.uint64, .uint64]), ("posix_memalign", [.uint64, .uint64, .uint64])]

/-- Runs the function `f` of `heapFunctions` on `args`. -/
def runOnHeap (f : Name) (args : List Int) : EvalM ForeignResult := do
  let powerOfTwo (n : Nat) : Bool := n != 0 && n &&& (n - 1) == 0
  match f, args with
  | "malloc", [n] => return given .uint64 (← newBlock n)
  | "calloc", [k, n] => return given .uint64 (← newBlock (k * n) (zeros := true))
  | "realloc", [address, n] => return given .uint64 (← resizeBlock address.toNat n)
  | "free", [address] => do freeBlock address.toNat; pure []
  | "aligned_alloc", [multiple, n] =>
    if !powerOfTwo multiple.toNat then
      noteError Core.argumentError
      return given .uint64 0
    return given .uint64 (← newBlock n (max 16 multiple.toNat))
  | "posix_memalign", [to, multiple, n] =>
    if !powerOfTwo multiple.toNat || multiple < 8 then return given .int32 Core.argumentError
    let made ← newBlock n (max 16 multiple.toNat)
    if made == 0 then return given .int32 memoryError
    writeMemory to.toNat ⟨((lowDigits 256 8 made).map UInt8.ofNat).toArray⟩
    pure (given .int32 0)
  | _, _ => throw (.outside s!"the C function `{f}`")

end MojoGrimoire.Interp
