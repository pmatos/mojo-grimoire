import MojoGrimoire.Core.ForeignNumbers
import MojoGrimoire.Interp.SystemCall

/-!
C functions that read and write memory (#1907): a number from a text, the
numbers of any size of GMP, and the threads and sleeps of the system. Files and
clocks are in `MojoGrimoire.Interp.SystemCall`: a C function that only calls the
system gives -1 for each of its errors (`orMinusOne`).

A number of GMP is a record of 16 bytes, which a program must not look into.
In the model the second word of the record leads to the location that holds the
whole number. So a program may move the record, as it may in C.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- What a C function gives: integers, each of a kind. -/
abbrev ForeignResult := List (IntKind × Int)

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

/-! # Time -/

/-- `nanosleep(time, 0)`. -/
def sleepFor (time rest : Nat) : EvalM Int := do
  if rest != 0 then throw (.outside "a sleep that gives what is left of it")
  let word (address : Nat) : EvalM Int := do pure (ScalarInt.ofInt .int64 (← readWord address)).toInt
  let (s, n) := (← word time, ← word (time + 8))
  if s < 0 || n < 0 || n ≥ 1000000000 then return -1
  discard (onSystem fun y => .done ((), { y with clock := y.clock + (s * 1000000000 + n).toNat }))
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
  | "open" => return [(.int32, orMinusOne (← openAt currentDirectory (address 0) (number 1)))]
  | "read" => return [(.int64, orMinusOne (← readDescriptor (number 0) (address 1) (number 2)))]
  | "clock_gettime" => return [(.int32, orMinusOne (← readTime (number 0) (address 1)))]
  | "nanosleep" => return [(.int32, ← sleepFor (address 0) (address 1))]
  | "getrusage" => return [(.int32, orMinusOne (← readUse (number 0) (address 1)))]
  | "malloc_trim" => pure [(.int32, 0)]
  | "pthread_attr_init" => do writeWords (address 0) (List.replicate 7 0); pure [(.int32, 0)]
  | "pthread_attr_setstacksize" => pure [(.int32, if number 1 < 16384 then 22 else 0)]
  | "pthread_attr_destroy" => pure [(.int32, 0)]
  | "pthread_join" => return [(.int32, ← joinThread (number 0) (address 1))]
  | _ => runBig f args

end MojoGrimoire.Interp
