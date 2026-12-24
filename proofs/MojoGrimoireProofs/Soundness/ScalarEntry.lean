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


/-- The body of every function of a source program is a source block. -/
theorem sourceBlock_of_fun (p : SourceProgram) {fd : FunDecl} (mem : fd ∈ p.core.funs) :
    sourceBlock fd.body = true := by
  have source := List.all_eq_true.mp (Bool.and_eq_true_iff.mp p.source).1 fd mem
  simp only [FunDecl.sourceSyntax, Bool.and_eq_true] at source
  exact source.2

end MojoGrimoire.Soundness
