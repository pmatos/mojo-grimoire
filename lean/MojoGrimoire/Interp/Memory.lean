import MojoGrimoire.Interp.Reserved
import MojoGrimoire.Interp.PointerTarget

/-!
Memory as bytes (#1903, #1907), for what reads or writes it whatever its type,
as the functions of C do.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The address that the pointer `v` to a value of the type `t` stands for. -/
def pointerAddress (t : Ty) (v : Value) : EvalM Nat := do
  let .pointer target := v | stuck "the address of a value that is no pointer"
  pure (addressWord (← target.number t))

/-- The type of a byte. -/
def byteTy : Ty := .num (.int .uint8)

/-- How many bytes are read or written at a time. -/
def bytesAtOnce : Nat := 64

/-- The `count` bytes from `address`. -/
def readMemory (address count : Nat) : EvalM ByteArray := do
  let mut read : ByteArray := .emptyWithCapacity count
  for k in List.range ((count + bytesAtOnce - 1) / bytesAtOnce) do
    let from_ := k * bytesAtOnce
    let n := min bytesAtOnce (count - from_)
    let .list es _ ← readRef (← placeAt (.array byteTy n) (address + from_))
      | noValue (address + from_) "too little memory"
    for v in es.toList do
      read := read.push ((v.bits?.getD 0).toUInt8)
  pure read

/-- Replaces the bytes from `address` by `bytes`. -/
def writeMemory (address : Nat) (bytes : ByteArray) : EvalM Unit := do
  for k in List.range ((bytes.size + bytesAtOnce - 1) / bytesAtOnce) do
    let from_ := k * bytesAtOnce
    let part := (bytes.extract from_ (from_ + bytesAtOnce)).toList
    let made := part.map fun b => Value.num (.int (.ofInt .uint8 b.toNat))
    writeRef (← placeAt (.array byteTy part.length) (address + from_) (vacant := true)) (.packed made)

/-- The bytes from `address` to the first zero byte, which is not one of them,
at most `fuel` of them. -/
def readToZero (address fuel : Nat) (read : ByteArray := .empty) : EvalM ByteArray :=
  match fuel with
  | 0 => throw (.outside "a text in memory with no zero byte after it")
  | fuel + 1 => do
    let b ← readRef (← placeAt byteTy (address + read.size))
    let b := (b.bits?.getD 0).toUInt8
    if b == 0 then pure read else readToZero address fuel (read.push b)

end MojoGrimoire.Interp
