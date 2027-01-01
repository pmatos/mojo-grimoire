import MojoGrimoire.Core.System

/-!
The flags of `open` (#1907), as Linux has them on a processor of the x86-64 kind: how a
program that calls the system says what it will do with a file.
-/

namespace MojoGrimoire.Core

/-- How the flags `flags` open a file. A flag that changes nothing that a program could find
out here is ignored, as the system ignores those it does not know. There is none for a flag that
the disk may not have. -/
def openModeOfFlags (flags : Nat) : Option OpenMode :=
  let has (flag : Nat) : Bool := flags &&& flag != 0
  let directory := has 0x10000
  let noFollow := has 0x20000
  let closesOnExec := has 0x80000
  if has 0x200000 then some { nameOnly := true, directory, noFollow, closesOnExec }
  -- A file with no name, and one that is read past the memory of the system.
  else if has 0x400000 || has 0x4000 then none
  else
    let access := flags % 4
    some {
      reads := access == 0 || access == 2
      writes := access == 1 || access == 2
      creates := has 0x40
      exclusive := has 0x80
      truncates := has 0x200
      appends := has 0x400
      directory, noFollow, closesOnExec }

end MojoGrimoire.Core
