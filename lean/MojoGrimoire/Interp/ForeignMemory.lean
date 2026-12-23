import MojoGrimoire.Core.ForeignNumbers
import MojoGrimoire.Interp.Memory

/-!
C functions that read and write memory (#1907): a number from a text, the
numbers of any size of GMP, and the files and clocks of the system.

A number of GMP is a record of 16 bytes, which a program must not look into.
In the model the second word of the record leads to the location that holds the
whole number. So a program may move the record, as it may in C.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- What a C function gives: integers, each of a kind. -/
abbrev ForeignResult := List (IntKind × Int)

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

/-! # Hidden values -/

/-- Keeps the value `v` for a C function, and gives the word by which a program
names it, which is not 0. -/
def hide (v : Value) : EvalM Int := do pure ((← alloc v).loc + 1)

/-- The location that the word `n` names (`hide`), if it still holds a value. -/
def hidden? (n : Int) : EvalM (Option Ref) := do
  let r : Ref := ⟨(n - 1).toNat, []⟩
  pure (if n > 0 && ((← get).store[r.loc]?).any (!· matches .uninit) then some r else none)

/-- The location of the whole number whose record is at `z`. -/
def bigNumber (z : Nat) : EvalM Ref := do
  let some r ← hidden? (← readWord (z + 8)) | throw (.outside "a number of GMP that is not initialized")
  pure r

/-- The whole number whose record is at `z`. -/
def readBig (z : Nat) : EvalM Int := do
  let .intLit n ← readRef (← bigNumber z) | throw (.outside "a number of GMP that is not initialized")
  pure n

/-- Runs the function `f` of GMP on `args`. Dividing by 0 ends a program with a
signal, and is outside the subset. -/
def runBig (f : Name) (args : List Int) : EvalM ForeignResult := do
  let outside {α : Type} : EvalM α := throw (.outside s!"a call of `{f}` of this form")
  match f, args with
  | "__gmpz_init", [z] => do writeWords z.toNat [0, ← hide (.intLit 0)]; pure []
  | "__gmpz_clear", [z] => do writeRef (← bigNumber z.toNat) .uninit; pure []
  | "__gmpz_size", [z] => return [(.uint64, digitCount 64 (← readBig z.toNat).natAbs)]
  | "__gmpz_import", [z, count, order, size, endian, nails, at_] =>
    let some o := WordOrder.of? order size endian nails | outside
    let bytes ← readMemory at_.toNat (count.toNat * o.size)
    writeRef (← bigNumber z.toNat) (.intLit (importNumber o count.toNat bytes.toList))
    pure []
  | "__gmpz_export", [to, countAt, order, size, endian, nails, z] =>
    let some o := WordOrder.of? order size endian nails | outside
    if to == 0 then outside
    let (bytes, count) := exportNumber o (← readBig z.toNat)
    writeMemory to.toNat ⟨bytes.toArray⟩
    if countAt != 0 then writeWords countAt.toNat [count]
    pure [(.uint64, to)]
  | "__gmpz_sizeinbase", [z, b] =>
    let some n := sizeInBase? (← readBig z.toNat) b | outside
    pure [(.uint64, n)]
  | _, [r, a, b] =>
    let x ← if f == "__gmpz_ui_pow_ui" then pure a else readBig a.toNat
    let y ← if f.endsWith "pow_ui" then pure b else readBig b.toNat
    if f.endsWith "pow_ui" && x.natAbs > 1 && y * (x.natAbs.log2 + 1) > 2 ^ 32 then
      throw (.outside "a power of more than 2^32 bits")
    let some n := gmpResult? f x y | outside
    writeRef (← bigNumber r.toNat) (.intLit n)
    pure []
  | _, _ => outside

/-! # Files and clocks -/

/-- `open(path, flags)` for reading only: the descriptor, or -1. -/
def openPath (path : Nat) (flags : Int) : EvalM Int := do
  if flags != 0 && flags != 0x80000 then throw (.outside "a file opened by C for more than reading")
  let some path := String.fromUTF8? (← readToZero path longestText) | throw (.outside "a path that is no text")
  match ← onSystem (·.openFile path { reads := true }) with
  | .ok d => pure d
  | .error _ => pure (-1)

/-- `read(d, to, n)`: how many bytes it copied, or -1. -/
def readDescriptor (d : Int) (to : Nat) (n : Int) : EvalM Int := do
  if d == 1 || d == 2 then throw (.outside "a C function on standard output or error")
  if d < 0 || n < 0 then return -1
  match ← onSystem (·.read d.toNat n.toNat) with
  | .ok bytes => do writeMemory to bytes; pure bytes.size
  | .error _ => pure (-1)

/-- The seconds between the start of 1970 and the start of the run on the
model's clock of the date. -/
def startDate : Nat := 1700000000

/-- `clock_gettime(k, to)` for the date, the clock that never goes back and the
one of the thread. The last two show the same: a program never waits for
another. -/
def readTime (k : Int) (to : Nat) : EvalM Int := do
  if k == 2 || (3 < k && k < 12) || k < 0 then throw (.outside s!"the clock {k} of `clock_gettime`")
  if k > 3 then return -1
  let .ok now ← onSystem (.done ·.readClock) | return -1
  let now := if k == 0 then now + startDate * 1000000000 else now
  writeWords to [now / 1000000000, now % 1000000000]
  pure 0

/-- `nanosleep(time, 0)`. -/
def sleepFor (time rest : Nat) : EvalM Int := do
  if rest != 0 then throw (.outside "a sleep that gives what is left of it")
  let word (address : Nat) : EvalM Int := do pure (ScalarInt.ofInt .int64 (← readWord address)).toInt
  let (s, n) := (← word time, ← word (time + 8))
  if s < 0 || n < 0 || n ≥ 1000000000 then return -1
  discard (onSystem fun y => .done ((), { y with clock := y.clock + (s * 1000000000 + n).toNat }))
  pure 0

/-- `getrusage(0, to)`: the time used, the most memory used in kilobytes, and
nothing of the rest. -/
def readUse (who : Int) (to : Nat) : EvalM Int := do
  if who == 1 || who == -1 then throw (.outside "what a thread or a child has used")
  if who != 0 then return -1
  let .ok now ← onSystem (.done ·.readClock) | return -1
  let memory := (← get).book.free / 1024 + 1
  let used : List Int := [now / 1000000000, now % 1000000000 / 1000, 0, 0, memory]
  writeWords to (used ++ List.replicate 13 0)
  pure 0

/-! # Threads -/

/-- Ends the wait for the thread `thread`, which ended when it was made, and
stores what its function returned at `to`, unless that is 0. -/
def joinThread (thread : Int) (to : Nat) : EvalM Int := do
  let some r ← hidden? thread | throw (.outside "a wait for a thread that is none, or no longer")
  let v ← readRef r
  writeRef r .uninit
  if to != 0 then
    let .intLit n := v | throw (.outside "the result of a thread whose function gives no word")
    writeWords to [n]
  pure 0

/-! # The table -/

/-- What the C functions of this file take: an address is a `UInt64`. -/
def memoryFunctions : List (Name × List IntKind) :=
  let binary := [.uint64, .uint64, .uint64]
  [("strtoull", [.uint64, .uint64, .int32]),
   ("__gmpz_init", [.uint64]), ("__gmpz_clear", [.uint64]), ("__gmpz_size", [.uint64]),
   ("__gmpz_import", [.uint64, .uint64, .int32, .uint64, .int32, .uint64, .uint64]),
   ("__gmpz_export", [.uint64, .uint64, .int32, .uint64, .int32, .uint64, .uint64]),
   ("__gmpz_sizeinbase", [.uint64, .int32]),
   ("__gmpz_mul", binary), ("__gmpz_gcd", binary), ("__gmpz_tdiv_q", binary), ("__gmpz_tdiv_r", binary),
   ("__gmpz_pow_ui", binary), ("__gmpz_ui_pow_ui", binary),
   ("open", [.uint64, .int32]), ("read", [.int32, .uint64, .int64]),
   ("clock_gettime", [.int32, .uint64]), ("nanosleep", [.uint64, .uint64]), ("getrusage", [.int32, .uint64]),
   ("malloc_trim", []),
   ("pthread_attr_init", [.uint64]), ("pthread_attr_setstacksize", [.uint64, .uint64]),
   ("pthread_attr_destroy", [.uint64]), ("pthread_join", [.uint64, .uint64])]

/-- Runs the function `f` of `memoryFunctions` on `args`. -/
def runOnMemory (f : Name) (args : List Int) : EvalM ForeignResult := do
  let address (k : Nat) : Nat := (args.getD k 0).toNat
  let number (k : Nat) : Int := args.getD k 0
  match f with
  | "strtoull" =>
    let text ← readToZero (address 0) longestText
    let (n, stop) := readUnsigned text.toList (number 2)
    if let (some stop, true) := (stop, address 1 != 0) then writeWords (address 1) [address 0 + stop]
    pure [(.uint64, n.toNat)]
  | "open" => return [(.int32, ← openPath (address 0) (number 1))]
  | "read" => return [(.int64, ← readDescriptor (number 0) (address 1) (number 2))]
  | "clock_gettime" => return [(.int32, ← readTime (number 0) (address 1))]
  | "nanosleep" => return [(.int32, ← sleepFor (address 0) (address 1))]
  | "getrusage" => return [(.int32, ← readUse (number 0) (address 1))]
  | "malloc_trim" => pure [(.int32, 0)]
  | "pthread_attr_init" => do writeWords (address 0) (List.replicate 7 0); pure [(.int32, 0)]
  | "pthread_attr_setstacksize" => pure [(.int32, if number 1 < 16384 then 22 else 0)]
  | "pthread_attr_destroy" => pure [(.int32, 0)]
  | "pthread_join" => return [(.int32, ← joinThread (number 0) (address 1))]
  | _ => runBig f args

end MojoGrimoire.Interp
