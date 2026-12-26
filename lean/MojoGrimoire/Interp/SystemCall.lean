import MojoGrimoire.Core.ForeignNumbers
import MojoGrimoire.Core.OpenFlags
import MojoGrimoire.Interp.Memory
import MojoGrimoire.Interp.OutputText

/-!
What the system does with files and with memory by pages when a program calls it (#1907).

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

/-- `openat(directory, path, flags, rights)`: the descriptor. The file that it makes gets the
`rights`, among which those to read and to write it have to be. -/
def openAt (directory : Int) (path : Nat) (flags : Int) (rights : Option Int) : EvalM Int := do
  let some access := openModeOfFlags (flags % 2 ^ 32).toNat | throw (.outside "flags of `open` that depend on the disk")
  if path < lowestAddress then return badAddress
  let some path := String.fromUTF8? (← readToZero path longestText) | throw (.outside "a path that is no text")
  let opened (s : System) (at_ : FilePlace) : Answer (Nat × System) := do
    let (d, new) ← { s with current := at_ }.openFile path access
    if access.creates && s.files.size != new.files.size && !(rights.any fun n => n.toNat &&& 0o600 == 0o600) then
      .outside "a new file that its owner may not read and write"
    return (d, { new with current := s.current })
  let r ← askSystem fun s =>
    if directory == currentDirectory || path == "" || path.startsWith "/" then opened s s.current else
    -- Standard output and error are no directories, and are not among the open files.
    match if directory < 0 then none else some (s.opened.lookup directory.toNat) with
    | some (some { target := .directory p, .. }) =>
      if s.entry p == .directory then opened s p else .outside "a path from a directory that is removed"
    | some (some _) => .failed .notADirectory
    | _ => .failed (if directory == 1 || directory == 2 then .notADirectory else .badDescriptor)
  pure (match r with
    | .ok d => d
    | .error e => failing e.number)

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

/-- Writes `bytes` to the open file `d`, to the standard output (1) or to the standard error
output (2), at once: how many it wrote. -/
def writeOutput (d : Int) (bytes : ByteArray) : EvalM Int := do
  if d == 1 || d == 2 then
    putOutputBytes d.toNat bytes
    return bytes.size
  onDescriptor d fun d s => match s.write d bytes with
    | .done s => .done (bytes.size, s)
    | .failed e => .failed e
    | .outside what => .outside what

/-- `write(d, from, n)`: how many bytes it wrote. -/
def writeDescriptor (d : Int) (from_ : Nat) (n : Int) : EvalM Int := do
  let ready ← if d == 1 || d == 2 then pure 0 else writeOutput d .empty
  if ready < 0 || n == 0 then return ready
  if n < 0 || from_ < lowestAddress then return badAddress
  if n > 2 ^ 32 then throw (.outside s!"{n} bytes of memory at once")
  writeOutput d (← readMemory from_ n.toNat)

/-- `pipe(to)`: the two ends of a new pipe, the one to read from first. -/
def makePipe (to : Nat) : EvalM Int := do
  let r ← askSystem fun s =>
    let k := s.pipes.size
    let add (s : System) (reads : Bool) : Nat × System :=
      let d := s.freeDescriptor
      (d, { s with opened := (d, { target := .pipe k reads, access := { reads, writes := !reads } }) :: s.opened })
    let (one, s) := add { s with pipes := s.pipes.push .empty } true
    let (other, s) := add s false
    .done ((one, other), s)
  let .ok (one, other) := r | return badArgument
  writeMemory to ⟨((lowDigits 256 4 one ++ lowDigits 256 4 other).map UInt8.ofNat).toArray⟩
  pure 0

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

/-- Where `mmap` puts `size` bytes for a program that takes the memory at `at_` for them, whatever
is there: at `at_`. The result is an error else. -/
def fixedPlace (at_ : Int) (size : Nat) : Except Int Nat :=
  if at_ % pageSize != 0 then .error badArgument
  else if at_ < 0 || at_ + size > addressLimit then .error (failing 12)
  else .ok at_.toNat

/-- `mmap(at, n, protection, flags, d, offset)`: new memory, in pages, and
where it starts. The memory is of zero bytes with the flag 0x20, and else of
the bytes of the open file `d`, which has to be open to be read, and to be written too when what
the program writes there goes to the file. What depends on the machine, how much memory
there is, is outside the subset. With the flag 0x10 the memory takes the place of what is
there. -/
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
  if flags % 4 == 3 || !onlyFlags flags.toNat 0x12C033 then throw (.outside "a call of `mmap` of this form")
  let fixed := has 0x10 && !has 0x100000
  let place ← if fixed then
      match fixedPlace at_ size with
      | .ok start =>
        if start < lowestAddress then throw (.outside "memory at an address that the system keeps free")
        if start + size > firstAddress then throw (.outside "memory at an address that the model gives to values")
        pure (some start)
      | .error e => return e
    else match ← placeFor at_ size (has 0x100000) with
      | .ok place => pure place
      | .error e => return e
  if flags % 4 == 0 then return badArgument
  let shared := flags % 4 == 1
  -- What a program may write, it may read here.
  let writable := protection == 2 || protection == 3
  if !writable && protection != 1 then throw (.outside "memory that a program may not read, or whose bytes it may run")
  let makeRoom : EvalM Unit := do if let (true, some start) := (fixed, place) then release start (start + size)
  match file? with
  | none =>
    if (n > 2 ^ 32 && !has 0x4000) || n > 2 ^ 44 then throw (.outside s!"{n} bytes of memory")
    makeRoom
    reserve size (if writable then none else some .empty) place (clears := if shared then .kept else .zeros)
  | some (f, bytes) =>
    if f.access.nameOnly then return failing FileError.badDescriptor.number
    if !f.access.reads || (shared && writable && !f.access.writes) then return failing FileError.noAccess.number
    let .file i := f.target | return failing 19
    if shared && writable then throw (.outside "memory whose changes go to a file")
    let bytes := bytes.extract offset.toNat bytes.size
    if size > pageEnd bytes.size then throw (.outside "memory after the end of a file")
    makeRoom
    -- The file must not change from now on, since the change would show here.
    discard (askSystem fun s => .done ((), { s with mapped := i :: s.mapped }))
    reserve size (some (bytes.extract 0 size)) place writable (if writable then .file else .zeros)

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

end MojoGrimoire.Interp
