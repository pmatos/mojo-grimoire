import MojoGrimoire.Core.FileText
import MojoGrimoire.Interp.Surroundings

/-!
What a run writes to its two outputs, and to its open files (#1821).

An output holds text, and a program may write bytes to it. The first bytes of a
character wait until the others come, from whatever writes them, so that a
character may be written in parts. A run that ends before that, or that writes
bytes that are no text, is outside the subset.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The operation `act` that only changes what surrounds the run, as one that
gives nothing else. -/
def changing (act : System → Answer System) (s : System) : Answer (Unit × System) :=
  match act s with
  | .done s => .done ((), s)
  | .failed e => .failed e
  | .outside what => .outside what

/-- How many of the last bytes of `bytes` begin a character of UTF-8 whose other
bytes are not there. -/
def unfinishedBytes (bytes : ByteArray) : Nat :=
  let length (b : UInt8) : Nat := if b ≥ 0xF0 then 4 else if b ≥ 0xE0 then 3 else if b ≥ 0xC0 then 2 else 1
  (([1, 2, 3].find? fun n => (bytes.data[bytes.size - n]?).any fun b => n ≤ bytes.size && length b > n).getD 0)

/-- Writes `text` to the output `d` at once: 1 is what the program prints, any
other is the standard error output. What goes there at compile time is lost. -/
def putOutput (d : Nat) (text : String) : EvalM Unit := do
  if d == 1 then emit text
  else modify fun m => { m with
    system := m.system.map fun s => { s with errorOutput := s.errorOutput.push text } }

/-- Writes `bytes` to the output `d` after those that wait there for the rest
of a character. -/
def putOutputBytes (d : Nat) (bytes : ByteArray) : EvalM Unit := do
  let waiting := ((← get).system.bind (·.unfinished.lookup d)).getD .empty
  let bytes := waiting ++ bytes
  let whole := bytes.size - unfinishedBytes bytes
  let .ok text := textOf (bytes.extract 0 whole) | throw (.outside "bytes on an output that are no UTF-8")
  let left := bytes.extract whole bytes.size
  if left.size != 0 && (← get).system.isNone then throw (.outside "a part of a character on an output")
  if left.size != 0 || waiting.size != 0 then modify fun m => { m with system := m.system.map fun s =>
    { s with unfinished := (if left.size == 0 then [] else [(d, left)]) ++ s.unfinished.filter (·.1 != d) } }
  if !text.isEmpty then putOutput d text

/-- The descriptor that the number `d` is. One below 0 is none, and stands for one that is never open. -/
def numberOf (d : Int) : Nat := if d < 0 then 2 ^ 32 else d.toNat

/-- The output of the program that has the descriptor `d`, if one has. Code that runs at compile
time finds the two in their places. -/
def outputOf (d : Nat) : EvalM (Option Nat) := do
  match (← get).system with
  | none => pure (if d == 1 || d == 2 then some d else none)
  | some s => match s.opened.lookup d with
    | some { target := .output k, .. } => pure (some k)
    | _ => pure none

/-- Writes `bytes` to the descriptor `d` at once. -/
def sendBytes (d : Nat) (bytes : ByteArray) : EvalM (Except FileError Unit) := do
  let some k ← outputOf d | onSystem (changing (·.write d bytes))
  putOutputBytes k bytes
  pure (.ok ())

/-- Writes `text` to the descriptor `d`. A write that fails is silent, and so is one at compile
time that goes to no output. -/
def writeText (d : Nat) (text : String) : EvalM Unit := do
  if let some k ← outputOf d then
    if ((← get).system.map (·.unfinished)).getD [] == [] then putOutput k text else putOutputBytes k text.toUTF8
  else if (← get).system.isSome then discard (onSystem (changing (·.write d text.toUTF8)))

end MojoGrimoire.Interp
