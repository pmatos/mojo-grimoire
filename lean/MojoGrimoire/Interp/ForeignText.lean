import MojoGrimoire.Core.ForeignText
import MojoGrimoire.Core.FloatRound
import MojoGrimoire.Interp.ForeignResult

/-!
C functions on texts and bytes in memory (#2086): those of `string.h`, and
those that read a number from a text.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- A block of bytes at `address`, `n` of them. -/
def bytesOf (address : Nat) (n : Int) : EvalM (List UInt8) := do
  if n > 2 ^ 32 then throw (.outside s!"{n} bytes of memory at once")
  pure (← readMemory address n.toNat).toList

/-- Writes the bytes `bytes` from `address` on. -/
def putBytes (address : Nat) (bytes : List UInt8) : EvalM Unit := writeMemory address ⟨bytes.toArray⟩

/-- What the functions of this file take: an address is a `UInt64`. -/
def textFunctions : List (Name × List IntKind) :=
  let two := [.uint64, .uint64]
  let three := [.uint64, .uint64, .uint64]
  let one := [IntKind.uint64, .int32]
  [("strlen", [.uint64]), ("strnlen", two), ("strcmp", two), ("strncmp", three), ("strcasecmp", two),
   ("strncasecmp", three), ("strcoll", two), ("strchr", one), ("strrchr", one), ("strstr", two), ("strspn", two),
   ("strcspn", two), ("strpbrk", two), ("strcpy", two), ("strncpy", three), ("stpcpy", two), ("strcat", two),
   ("strncat", three), ("strtok", two), ("memcpy", three), ("memmove", three), ("memcmp", three), ("bcmp", three),
   ("memset", [.uint64, .int32, .uint64]), ("memchr", [.uint64, .int32, .uint64]),
   ("memmem", [.uint64, .uint64, .uint64, .uint64]), ("bzero", two)]

/-- The next word of the text at `text` between the bytes of the text at
`set`, whose end it marks with a zero byte. With no text the functions goes on
where it stopped. -/
def takeWord (text set : Nat) : EvalM Nat := do
  let at_ ← if text == 0 then do pure (← foreignState).word else pure text
  if at_ == 0 then throw (.outside "`strtok` with no text")
  let bytes ← textAt at_
  match nextWord (← textAt set) bytes with
  | none =>
    changeForeign fun s => { s with word := at_ + bytes.length }
    pure 0
  | some (skipped, size, more) =>
    let stop := at_ + skipped + size
    if more then putBytes stop [0]
    changeForeign fun s => { s with word := if more then stop + 1 else stop }
    pure (at_ + skipped)

/-- The type of the elements of the memory at `address`, if it starts one of
them. -/
def elementAt (address : Nat) : EvalM (Option Ty) := do
  let book := (← get).book
  let some e := book.find address |>.bind (book.entries[·]?) | return none
  let t := match e.ty with
    | .array t _ => t
    | t => t
  if e.gone || t == .unknown then return none
  let size ← strideOf t
  pure (if size != 0 && (address - e.start) % size == 0 then some t else none)

/-- Runs the function `f` of `textFunctions` on `args`. -/
def runOnText (f : Name) (args : List Int) : EvalM ForeignResult := do
  let a := (args.getD 0 0).toNat
  let b := (args.getD 1 0).toNat
  let n := args.getD 2 0
  let byte := UInt8.ofNat ((args.getD 1 0) % 256).toNat
  let place (k : Option Nat) : ForeignResult := given .uint64 (k.elim 0 (a + ·))
  let order (x y : List UInt8) : ForeignResult := given .int32 (compareBytes x y)
  -- Two texts in one memory must not overlap in the functions that copy.
  let apart (to from_ count : Nat) : EvalM Unit := do
    if count != 0 && to < from_ + count && from_ < to + count then
      throw (.outside s!"`{f}` on memory that overlaps")
  match f with
  | "strlen" => return given .uint64 (← textAt a).length
  | "strnlen" => return given .uint64 (← textUpTo a b).length
  | "strcmp" | "strcoll" => return order (← textAt a) (← textAt b)
  | "strncmp" => return order (← textUpTo a n) (← textUpTo b n)
  | "strcasecmp" => return order ((← textAt a).map lowerByte) ((← textAt b).map lowerByte)
  | "strncasecmp" => return order ((← textUpTo a n).map lowerByte) ((← textUpTo b n).map lowerByte)
  | "strchr" => return place (((← textAt a) ++ [0]).findIdx? (· == byte))
  | "strrchr" =>
    let text := (← textAt a) ++ [0]
    return place ((text.reverse.findIdx? (· == byte)).map (text.length - 1 - ·))
  | "strstr" => return place (findBytes (← textAt b) (← textAt a))
  | "strspn" =>
    let set ← textAt b
    return given .uint64 ((← textAt a).takeWhile (set.contains ·)).length
  | "strcspn" =>
    let set ← textAt b
    return given .uint64 ((← textAt a).takeWhile (!set.contains ·)).length
  | "strpbrk" =>
    let set ← textAt b
    return place ((← textAt a).findIdx? (set.contains ·))
  | "strcpy" | "stpcpy" =>
    let text ← textAt b
    apart a b (text.length + 1)
    putText a text
    return given .uint64 (if f == "strcpy" then a else a + text.length)
  | "strncpy" =>
    let text ← textUpTo b n
    apart a b text.length
    putBytes a (text ++ List.replicate (n.toNat - text.length) 0)
    return given .uint64 a
  | "strcat" | "strncat" =>
    let text ← if f == "strcat" then textAt b else textUpTo b n
    let stop := a + (← textAt a).length
    apart stop b (text.length + 1)
    putText stop text
    return given .uint64 a
  | "strtok" => return given .uint64 (← takeWord a b)
  | "memcpy" | "memmove" =>
    if f == "memcpy" then apart a b n.toNat
    moveBytes a b n.toNat
    return given .uint64 a
  | "memcmp" | "bcmp" =>
    if n > 2 ^ 32 then throw (.outside s!"{n} bytes of memory at once")
    compareMemory a b n.toNat
  | "memset" => do putBytes a (List.replicate n.toNat byte); return given .uint64 a
  | "bzero" => do putBytes a (List.replicate b 0); return []
  | "memmem" => return place (findBytes (← bytesOf n.toNat (args.getD 3 0)) (← bytesOf a b))
  | "memchr" => return place ((← bytesOf a n).findIdx? (· == byte))
  | _ => throw (.outside s!"the C function `{f}`")
where
  /-- Compares the `n` bytes from `a` on with those from `b` on. It stops at the first that differ, and
  so memory may end after them. -/
  compareMemory (a b : Nat) : Nat → EvalM ForeignResult
    | 0 => pure (given .int32 0)
    | n + 1 => do
      let byteAt (address : Nat) : EvalM UInt8 := do pure (((← readRef (← placeAt byteTy address)).bits?.getD 0).toUInt8)
      let (x, y) := (← byteAt a, ← byteAt b)
      if x == y then compareMemory (a + 1) (b + 1) n else pure (given .int32 (compareBytes [x] [y]))
  /-- Copies the `n` bytes from `from_` on to those from `to` on: whole values
  where both hold a row of one type, and else bytes. -/
  moveBytes (to from_ n : Nat) : EvalM Unit := do
    if n == 0 then return
    if let some t ← elementAt from_ then
      let size ← strideOf t
      let free := (← elementAt to) matches none
      let same := (← elementAt to).any fun u => AddressBook.plainTy u == AddressBook.plainTy t
      if size > 1 && n % size == 0 && (free || same) then
        -- A value may be missing in the memory that is copied, and then it is in the copy.
        let vs ← (List.range (n / size)).mapM fun k => do
          inspectRef (← placeAt t (from_ + k * size) (vacant := true))
        for (v, k) in vs.zipIdx do
          writeRef (← placeAt t (to + k * size) (vacant := true)) v
        return
    writeMemory to (← readMemory from_ n)

/-! # Numbers from texts -/

/-- What the functions take that read a number from a text. -/
def numberFunctions : List (Name × List IntKind) :=
  let whole := [IntKind.uint64, .uint64, .int32]
  [("strtol", whole), ("strtoll", whole), ("strtoul", whole), ("strtoull", whole), ("strtoimax", whole),
   ("strtoumax", whole), ("strtod", [.uint64, .uint64]), ("strtof", [.uint64, .uint64]), ("atoi", [.uint64]),
   ("atol", [.uint64]), ("atoll", [.uint64]), ("atof", [.uint64])]

/-- Runs the function `f` of `numberFunctions` on `args`: it notes the error
and stores where the number ends, unless the address for that is 0. -/
def readNumber (f : Name) (args : List Int) : EvalM ForeignResult := do
  let a := (args.getD 0 0).toNat
  let text ← textAt a
  let settle {α : Type} (r : NumberRead α) (x : Number) : EvalM ForeignResult := do
    if let some e := r.error then noteError e
    if let (some stop, true) := (r.stop, args.getD 1 0 != 0) then writeWords (args.getD 1 0).toNat [a + stop]
    pure [x]
  match f with
  | "strtoull" | "strtoul" | "strtoumax" =>
    let r := readUnsigned text (args.getD 2 0)
    settle r (.int (.ofInt .uint64 r.value.toNat))
  | "strtol" | "strtoll" | "strtoimax" =>
    let r := readSigned text (args.getD 2 0)
    settle r (.int (.ofInt .int64 r.value))
  | "atoi" | "atol" | "atoll" =>
    let r := readSigned text 10
    -- The result of `atoi` is the low half of what `strtol` gives.
    settle r (if f == "atoi" then .int (.ofInt .int32 r.value) else .int (.ofInt .int64 r.value))
  | "strtof" =>
    let r := readFloat .float32 text
    settle r (.float r.value)
  | _ =>
    let r := readFloat .float64 text
    settle r (.float r.value)

end MojoGrimoire.Interp
