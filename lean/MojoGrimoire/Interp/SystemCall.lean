import MojoGrimoire.Core.ForeignNumbers
import MojoGrimoire.Interp.Memory

/-!
What the system does when a program calls it (#1907): files, memory by pages,
and clocks.

Each call gives a number, and an error as the negative of the error's own
number. A C function of the same name gives -1 for all of them. A program may
call the system through such a function (`MojoGrimoire.Interp.Foreign`), or
itself, by a number (`systemCall`). `tests/sweep/system-calls/README.md` has the
rules.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The bytes of the word `n`, the lowest first. -/
def wordBytes (n : Int) : ByteArray := ⟨((lowDigits 256 8 (n % 2 ^ 64).toNat).map UInt8.ofNat).toArray⟩

/-- The word at `address`. -/
def readWord (address : Nat) : EvalM Nat := do
  pure (ofDigits 256 ((← readMemory address 8).toList.map (·.toNat)))

/-- Writes the words `ns` from `address` on. -/
def writeWords (address : Nat) (ns : List Int) : EvalM Unit :=
  writeMemory address (ns.foldl (fun bytes n => bytes ++ wordBytes n) .empty)

/-- The bytes of the longest text that a C function reads. -/
def longestText : Nat := 2 ^ 32

/-! # Errors -/

/-- The result of a call that fails, for the error with the number `n`. -/
def failing (n : Nat) : Int := -n

/-- An address that leads nowhere. -/
def badAddress : Int := failing 14

/-- An argument that has no meaning. -/
def badArgument : Int := failing 22

/-- The first address that a program may use: the system keeps those before it
free. -/
def lowestAddress : Nat := 65536

/-- The address after the last one that a program may use. -/
def addressLimit : Nat := 2 ^ 47 - pageSize

/-! # Files -/

/-- The descriptor that stands for the directory where the program runs. -/
def currentDirectory : Int := -100

/-- An operation on the open file `d`. The model does not say what a program
does with its standard output and error. -/
def onDescriptor (d : Int) (act : Nat → System → Answer (Int × System)) : EvalM Int := do
  if d == 1 || d == 2 then throw (.outside "a call of the system about standard output or error")
  if d < 0 then return failing FileError.badDescriptor.number
  match ← askSystem (act d.toNat) with
  | .ok n => pure n
  | .error e => pure (failing e.number)

/-- `openat(directory, path, flags)` for reading only: the descriptor. -/
def openAt (directory : Int) (path : Nat) (flags : Int) : EvalM Int := do
  if flags != 0 && flags != 0x80000 then throw (.outside "a file that the system opens for more than reading")
  if path < lowestAddress then return badAddress
  let some path := String.fromUTF8? (← readToZero path longestText) | throw (.outside "a path that is no text")
  if directory != currentDirectory && path != "" && !path.startsWith "/" then
    let target ← onDescriptor directory fun d s => match s.opened.lookup d with
      | none => .failed .badDescriptor
      | some f => if f.target == .directory then .outside "a path from an open directory" else .failed .notADirectory
    return target
  match ← askSystem (·.openFile path { reads := true }) with
  | .ok d => pure d
  | .error e => pure (failing e.number)

/-- `close(d)`. -/
def closeDescriptor (d : Int) : EvalM Int :=
  onDescriptor d fun d s => match s.closeFile d with
    | .done s => .done (0, s)
    | .failed e => .failed e
    | .outside what => .outside what

/-- `read(d, to, n)`: how many bytes it copied. -/
def readDescriptor (d : Int) (to : Nat) (n : Int) : EvalM Int := do
  let left ← onDescriptor d fun d s => match s.read d addressLimit with
    | .done (bytes, _) => .done (bytes.size, s)
    | .failed e => .failed e
    | .outside what => .outside what
  if left < 0 then return left
  if n < 0 || (to < lowestAddress && min n left > 0) then return badAddress
  match ← askSystem (·.read d.toNat n.toNat) with
  | .ok bytes => do writeMemory to bytes; pure bytes.size
  | .error e => pure (failing e.number)

/-- `lseek(d, n, how)`: the new position. -/
def seekIn (d n how : Int) : EvalM Int :=
  onDescriptor d fun d s =>
    let to (whence : Whence) : Answer (Int × System) := match s.seek d n whence with
      | .done (k, s) => .done (k, s)
      | .failed e => .failed e
      | .outside what => .outside what
    match how, (s.opened.lookup d).isSome with
    | _, false => .failed .badDescriptor
    | 0, _ => to .start
    | 1, _ => to .here
    | 2, _ => to .fromEnd
    | how, _ => if how == 3 || how == 4 then .outside "a move to the data of a file" else .failed .invalidArgument

/-! # Memory -/

/-- Whether all bits of `n` are among those of `among`. -/
def onlyFlags (n among : Nat) : Bool := n &&& among == n

/-- Where `mmap` puts `size` bytes for a program that asks for the address
`at_`: there, where that is free, and else at an address that the system
chooses, for which it gives none. With `strict` it is there or not at all. The
result is an error else. -/
def placeFor (at_ : Int) (size : Nat) (strict : Bool) : EvalM (Except Int (Option Nat)) := do
  let start := at_.toNat / pageSize * pageSize
  if strict && (at_ < 0 || start + size > addressLimit) then return .error (failing 12)
  if strict && at_ % pageSize != 0 then return .error badArgument
  if at_ < pageSize || start + size > addressLimit then
    if strict then throw (.outside "memory at an address that the system keeps free")
    return .ok none
  if start < lowestAddress then throw (.outside "memory at an address that the system keeps free")
  if (← unusedParts start (start + size)) == [(start, start + size)] then
    if start + size > firstAddress then throw (.outside "memory at an address that the model gives to values")
    return .ok (some start)
  pure (if strict then .error (failing FileError.alreadyThere.number) else .ok none)

/-- `mmap(at, n, protection, flags, d, offset)`: new memory, in pages, and
where it starts. The memory is of zero bytes with the flag 0x20, and else of
the bytes of the open file `d`. What depends on the machine, how much memory
there is, is outside the subset. -/
def mapMemory (at_ n protection flags d offset : Int) : EvalM Int := do
  let has (flag : Nat) : Bool := flags.toNat &&& flag != 0
  if offset % pageSize != 0 then return badArgument
  let file? ← askSystem fun s => .done (s.opened.lookup d.toNat |>.map fun f => (f, s.contents f.target), s)
  let file? := if has 0x20 || d < 0 then none else file?.toOption.join
  if !has 0x20 && (d == 1 || d == 2) then throw (.outside "a call of the system about standard output or error")
  if !has 0x20 && file?.isNone then return failing FileError.badDescriptor.number
  if n == 0 then return badArgument
  if n < 0 || n > addressLimit then return failing 12
  if offset < 0 then return failing 75
  let size := pageEnd n.toNat
  if flags % 4 == 3 || !onlyFlags flags.toNat 0x12C023 then throw (.outside "a call of `mmap` of this form")
  let place ← match ← placeFor at_ size (has 0x100000) with
    | .ok place => pure place
    | .error e => return e
  if flags % 4 == 0 then return badArgument
  match file? with
  | none =>
    if protection != 3 then throw (.outside "memory that a program may not both read and write")
    if (n > 2 ^ 32 && !has 0x4000) || n > 2 ^ 44 then throw (.outside s!"{n} bytes of memory")
    reserve size none place
  | some (f, bytes) =>
    if !(f.target matches .file _) then return failing 19
    let bytes := bytes.extract offset.toNat bytes.size
    if protection != 1 || size > pageEnd bytes.size then throw (.outside "a file mapped to memory in this form")
    reserve size (some (bytes.extract 0 size)) place

/-- `munmap(at, n)`: gives back the pages with the `n` bytes from `at_`. -/
def unmapMemory (at_ n : Int) : EvalM Int := do
  if at_ < 0 || at_ % pageSize != 0 || n ≤ 0 || at_ + n > addressLimit then return badArgument
  release at_.toNat (pageEnd (at_ + n).toNat)
  pure 0

/-- `madvise(at, n, what)`: only the advice 4, that the pages with the `n`
bytes from `at_` are not needed, changes something: those that are in use, also
when others are not, which is an error. The advice 23, to get pages that can be
written, is one for memory that a program may only read. -/
def adviseMemory (at_ n what : Int) : EvalM Int := do
  if (8 ≤ what && what ≤ 13) || (16 ≤ what && what ≤ 21) || what == 24 || what == 25 || what == 100 || what == 101 then
    throw (.outside s!"the advice {what} of `madvise`")
  let known := (0 ≤ what && what ≤ 4) || what == 14 || what == 15 || what == 22 || what == 23
  if !known || at_ < 0 || at_ % pageSize != 0 || n < 0 then return badArgument
  if n == 0 then return 0
  let (low, high) := (at_.toNat, pageEnd (at_ + n).toNat)
  let all ← isReserved low high
  if what == 4 then clear low high
  let book := (← get).book
  if what == 23 && (book.within low high).any fun (_, e) => book.readOnly.contains e.home.loc then
    if all then return badArgument else throw (.outside "pages for memory of two kinds")
  pure (if all then 0 else failing 12)

/-! # Clocks -/

/-- The seconds between the start of 1970 and the start of the run on the
model's clock of the date. -/
def startDate : Nat := 1700000000

/-- `clock_gettime(k, to)` for the date, the clock that never goes back and the
one of the thread. The last two show the same: a program never waits for
another. -/
def readTime (k : Int) (to : Nat) : EvalM Int := do
  if k == 2 || (3 < k && k < 10) || k == 11 || k < 0 then throw (.outside s!"the clock {k} of `clock_gettime`")
  if k > 3 then return badArgument
  let .ok now ← askSystem (.done ·.readClock) | return badArgument
  let now := if k == 0 then now + startDate * 1000000000 else now
  if to < lowestAddress then return badAddress
  writeWords to [now / 1000000000, now % 1000000000]
  pure 0

/-- `getrusage(0, to)`: the time used, the most memory used in kilobytes, and
nothing of the rest. -/
def readUse (who : Int) (to : Nat) : EvalM Int := do
  if who == 1 || who == -1 then throw (.outside "what a thread or a child has used")
  if who != 0 then return badArgument
  if to < lowestAddress then return badAddress
  let .ok now ← askSystem (.done ·.readClock) | return badArgument
  let memory := ((← get).book.free - firstAddress) / 1024 + 1
  let used : List Int := [now / 1000000000, now % 1000000000 / 1000, 0, 0, memory]
  writeWords to (used ++ List.replicate 13 0)
  pure 0

/-! # The table -/

/-- `execve(path, arguments, variables)` where it fails: no file of the model
is a program. The program itself, started again, is outside the subset. -/
def executePath (path : Nat) : EvalM Int := do
  if path < lowestAddress then return badAddress
  let some path := String.fromUTF8? (← readToZero path longestText) | throw (.outside "a path that is no text")
  let there ← askSystem fun s => match s.resolve path with
    | .done p => if s.entry p == .missing then .failed .noSuchFile else .done ((), s)
    | .failed e => .failed e
    | .outside what => .outside what
  pure (failing (match there with | .ok _ => 13 | .error e => e.number))

/-- The number of the program among those that run. The machine gives it, and
the model has always the same. -/
def processNumber : Int := 1000

/-- What the call of the system with the number `n` reads from the registers
for arguments, and what it does, if the model has it. -/
def systemCall (n : Int) : Option (List IntKind × (List Int → EvalM Int)) :=
  let address (n : Int) : Nat := (n % 2 ^ 64).toNat
  let entry (ks : List IntKind) (run : List Int → Option (EvalM Int)) : Option (List IntKind × (List Int → EvalM Int)) :=
    some (ks, fun ns => (run ns).getD (stuck "a call of the system with too few arguments"))
  match n with
  | 0 => entry [.int32, .uint64, .int64] fun | [d, to, n] => readDescriptor d (address to) n | _ => none
  | 3 => entry [.int32] fun | [d] => closeDescriptor d | _ => none
  | 8 => entry [.int32, .int64, .int32] fun | [d, n, how] => seekIn d n how | _ => none
  | 9 => entry [.int64, .int64, .int32, .int32, .int32, .int64] fun
    | [at_, n, protection, flags, d, offset] => mapMemory at_ n protection flags d offset
    | _ => none
  | 11 => entry [.int64, .int64] fun | [at_, n] => unmapMemory at_ n | _ => none
  | 28 => entry [.int64, .int64, .int32] fun | [at_, n, what] => adviseMemory at_ n what | _ => none
  | 39 => entry [] fun _ => some (pure processNumber)
  | 59 => entry [.uint64, .uint64, .uint64] fun | [path, _, _] => executePath (address path) | _ => none
  | 98 => entry [.int32, .uint64] fun | [who, to] => readUse who (address to) | _ => none
  | 228 => entry [.int32, .uint64] fun | [k, to] => readTime k (address to) | _ => none
  | 257 => entry [.int32, .uint64, .int32] fun
    | [directory, path, flags] => openAt directory (address path) flags
    | _ => none
  | _ => none

end MojoGrimoire.Interp
