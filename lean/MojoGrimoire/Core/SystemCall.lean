import MojoGrimoire.Core.Foreign

/-!
How a program calls the system by the instruction `syscall` (#1907), as Linux
has it on a processor of the x86-64 kind.

The number of the call is in the register `rax`, and its arguments are in six
others. The result comes back in `rax`, and the instruction changes `rcx` and
`r11`. The program says so in a text of *constraints*, such as
`={rax},{rax},{rdi},~{rcx},~{r11},~{memory}`: where the result is, where each
argument goes, and what else changes.
-/

namespace MojoGrimoire.Core

/-- The registers that the system reads: the number of the call, then its
arguments in order. -/
def systemRegisters : List String := ["rax", "rdi", "rsi", "rdx", "r10", "r8", "r9"]

/-- The registers that the arguments go to by the constraints `text`, when they
describe a call of the system, with a result or without one. The text must name
all that the instruction changes, since the program is not defined otherwise. A
place given as `0` is that of the result. -/
def systemInputs? (hasResult : Bool) (text : String) : Option (List String) := do
  let parts := text.splitOn ","
  let parts ← if hasResult then (if parts.head? == some "={rax}" then some parts.tail else none) else some parts
  let (inputs, changed) := parts.span (!·.startsWith "~")
  guard (["~{rcx}", "~{r11}", "~{memory}"].all changed.contains && changed.all (·.startsWith "~{"))
  let registers ← inputs.mapM fun i =>
    if i == "0" && hasResult then some "rax" else systemRegisters.find? fun r => i == s!"\{{r}}"
  guard (registers.contains "rax" && registers.eraseDups.length == registers.length)
  return registers

/-- The start of the names that stand for a call of the system. -/
def systemPrefix : String := "syscall "

/-- The name of the call of the system whose arguments are in `registers`. It
stands where that of a C function does. -/
def systemCallName (registers : List String) : Name := systemPrefix ++ " ".intercalate registers

/-- The registers of the call of the system that the name `f` stands for, if it
does for one. -/
def callRegisters? (f : Name) : Option (List String) :=
  (f.dropPrefix? systemPrefix).map (·.toString.splitOn " ")

end MojoGrimoire.Core
