import MojoGrimoire.Core.Source
import MojoGrimoireProofs.Soundness.ListElab

/-!
The entry point for the proof about a source program of functions with
list locals and `read` struct parameters. Source names, and scalar types
and lists of them, which need no destruction, suffice to make the
executable elaboration an identity on the functions of this fragment, and
the fragment leaves its structs as they are.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Elab MojoGrimoire.Check

/-- Elaborating any source program of the fragment gives back the
identical program. No acceptance, execution or declaration-order
assumption is needed. -/
theorem elabProgram_struct_source (p : SourceProgram) (h : OpFunctions p.core) :
    elabProgram p.core = p.core := by
  apply elabProgram_struct p.core h
  intro fd mem
  exact declaredBlock_struct_source fd.body (opFun_parts (h.2 fd mem)).2.2.2.2 (sourceBlock_of_fun p mem)

end MojoGrimoire.Soundness
