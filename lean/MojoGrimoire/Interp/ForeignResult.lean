import MojoGrimoire.Core.ForeignNumbers
import MojoGrimoire.Interp.Memory

/-!
What a C function gives to the program that calls it (#1907, #2086): numbers,
of which the type that the program takes says how they are read, and the number
of the error that it notes when it fails.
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

/-- What a C function gives: numbers of the sizes that C declares. -/
abbrev ForeignResult := List Number

/-- The result `n`, an integer of the kind `k`. -/
def given (k : IntKind) (n : Int) : ForeignResult := [.int (.ofInt k n)]

/-- What the C library keeps between two calls. -/
def foreignState : EvalM ForeignState := do
  let some s := (← get).system | throw (.outside "a C function with a memory of its own, at compile time")
  pure s.foreign

/-- Changes what the C library keeps between two calls. -/
def changeForeign (change : ForeignState → ForeignState) : EvalM Unit :=
  modify fun m => { m with system := m.system.map fun s => { s with foreign := change s.foreign } }

/-- Notes that the last error has the number `e`. -/
def noteError (e : Int) : EvalM Unit := changeForeign fun s => { s with error := e }

/-- Notes the error `e`, and gives -1, as most functions do that fail. -/
def failing (e : FileError) : EvalM Int := do
  noteError e.number
  pure (-1)

/-- The bytes of the longest text that a C function reads. -/
def longestText : Nat := 2 ^ 32

/-- The bytes of the text at `address`, before its zero byte. -/
def textAt (address : Nat) : EvalM (List UInt8) := do pure (← readToZero address longestText).toList

/-- The text at `address`, or its first `n` bytes when it has no fewer. -/
def textUpTo (address : Nat) (n : Int) : EvalM (List UInt8) := do
  let rec go : Nat → Nat → List UInt8 → EvalM (List UInt8)
    | 0, _, read => pure read.reverse
    | left + 1, k, read => do
      let b := ((← readRef (← placeAt byteTy (address + k))).bits?.getD 0).toUInt8
      if b == 0 then pure read.reverse else go left (k + 1) (b :: read)
  go (min n.toNat longestText) 0 []

/-- Writes the bytes `text` and a zero byte from `address` on. -/
def putText (address : Nat) (text : List UInt8) : EvalM Unit := writeMemory address ⟨(text ++ [0]).toArray⟩

/-- The bytes `bytes` as text of the program. -/
def programText (bytes : List UInt8) (what : String) : EvalM String := do
  let some text := String.fromUTF8? ⟨bytes.toArray⟩ | throw (.outside s!"{what} that is no UTF-8")
  pure text

end MojoGrimoire.Interp
