import MojoGrimoire.Core.Marks
import MojoGrimoire.Interp.SystemCall
import MojoGrimoire.Interp.ForeignResult
import MojoGrimoire.Interp.Turn

/-!
Marks in the run, and jumps back to them (#1947): the instructions
`llvm.eh.sjlj.setjmp` and `llvm.eh.sjlj.longjmp`.

A program keeps a mark in a buffer of five words. It writes the address of the
frame to the first and that of the stack to the third. Setting the mark fills
the second, and gives 0. A jump to the buffer never returns: the run goes on
where the mark was set, which gives 1 this time. The machine stays as it is, so
nothing that the program did in between is undone, and the values of the
functions that the jump leaves never end.

So a mark is what the run had left to do. The thread keeps it
(`MojoGrimoire.Interp.Thread.marks`), and the buffer holds only its number. The
rules are in `tests/sweep/jumps/README.md`.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The address that each function has for its frame. A program can do
nothing with it but hand it to a jump. -/
def frameAddress : Nat := 2 ^ 47 - 4096

/-- The address that each function has for the end of the stack. -/
def stackAddress : Nat := frameAddress - 1024

/-- Sets a mark in the buffer at `buffer`: 0, and 1 each time that a jump leads
here. The number of the mark is a location, which says whether one has. -/
def setMark (buffer : Nat) : EvalM Int := do
  let mark ← alloc (.bool false)
  writeWords (buffer + 8) [mark.loc]
  await (.mark buffer mark.loc)
  return if (← get).store[mark.loc]? matches some (.bool true) then 1 else 0

/-- Goes on at the mark that the buffer at `buffer` holds. -/
def jumpTo (buffer : Nat) : EvalM Unit := do
  if (← readWord buffer) != frameAddress || (← readWord (buffer + 16)) != stackAddress then
    throw (.outside "a jump to a mark without the addresses of the frame and the stack")
  await (.jump (← readWord (buffer + 8)))

/-- Runs the instruction `f` of `markInstructions` on `args`. -/
def runOnMarks (f : Name) (args : List Int) : EvalM ForeignResult := do
  let a := args.headD 0
  match f with
  | "llvm.frameaddress" | "llvm.frameaddress.p0" =>
    if a != 0 then throw (.outside "the frame of a caller")
    return given .uint64 frameAddress
  | "llvm.stacksave" | "llvm.stacksave.p0" => return given .uint64 stackAddress
  | "llvm.eh.sjlj.setjmp" => return given .int32 (← setMark a.toNat)
  | _ => do jumpTo a.toNat; return []

end MojoGrimoire.Interp
