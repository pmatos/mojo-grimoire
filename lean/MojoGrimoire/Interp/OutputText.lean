import MojoGrimoire.Core.FileText
import MojoGrimoire.Interp.Machine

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

/-- Writes `text` to the descriptor `d`: 1 is what the program prints, 2 the
standard error output. What is written to a file that is only read is lost, and
so is what goes to the standard error output at compile time. -/
def writeText (d : Nat) (text : String) : EvalM Unit := do
  if d == 1 || d == 2 then
    if ((← get).system.map (·.unfinished)).getD [] == [] then putOutput d text else putOutputBytes d text.toUTF8
  else let _ ← onSystem (changing (·.write d text.toUTF8))

end MojoGrimoire.Interp
