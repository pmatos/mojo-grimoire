import MojoGrimoireProofs.Check.KeepSimple
import MojoGrimoireProofs.Check.ArgOrderFacts
import MojoGrimoireProofs.Check.KeepReads
import MojoGrimoireProofs.Check.ListElementWrite
import MojoGrimoireProofs.Check.RefPassing

/-!
Passing overlapping parts of a variable to a call (#34). A field
path can pass through several structs. For two direct borrows of
the same variable, one path being a prefix of the other is enough
to force both to be reads. The same argument applies to lists.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core CallInput TypeCleanup RootCleanup

/-- An ordinary function found by name is the selected callee. -/
theorem findCallee_direct {prog : Program} {f : Name} {fd : FunDecl}
    (found : prog.funs.find? (·.name == f) = some fd) : findCallee prog f = some fd := by
  simp [findCallee, findFun, found]

end MojoGrimoire.Check
