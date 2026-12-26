import MojoGrimoire.Core.Types

/-!
The instructions of `llvm_intrinsic` that work on the run itself (#1947): a
mark in the run, a jump back to it, and the two addresses that a program keeps
with a mark. What they do is in `MojoGrimoire.Interp.Marks`.
-/

namespace MojoGrimoire.Core

/-- The instructions that work on the run itself, with the numbers that they
take: the addresses of the frame and of the stack, a mark, and a jump back to
it. The end `.p0` of a name says that the address is one of ordinary memory. A
call of one is like that of a C function. -/
def markInstructions : List (Name × List IntKind) :=
  [("llvm.frameaddress", [.int32]), ("llvm.frameaddress.p0", [.int32]), ("llvm.stacksave", []),
   ("llvm.stacksave.p0", []), ("llvm.eh.sjlj.setjmp", [.uint64]), ("llvm.eh.sjlj.longjmp", [.uint64])]

end MojoGrimoire.Core
