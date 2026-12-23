import MojoGrimoireProofs.Soundness.InitializerGrammarProof
import MojoGrimoireProofs.Soundness.CheckFunctions
import MojoGrimoireProofs.Soundness.ScalarFrame
import MojoGrimoireProofs.Soundness.StructArgs
import MojoGrimoireProofs.Soundness.Execution
import MojoGrimoire.Soundness.Statement
import MojoGrimoireProofs.Soundness.ScopedBody
import MojoGrimoireProofs.Soundness.ScalarBlockCheck
import MojoGrimoireProofs.Soundness.ScalarCleanup
import MojoGrimoireProofs.Soundness.ScalarEntry
import MojoGrimoireProofs.Soundness.Source

/-!
Soundness for programs of functions with `read` struct parameters and
list locals, and so for programs of scalar functions. Each accepted
program runs its `main`, found among any number of functions, on the
actual elaborator and interpreter at every fuel and available stack
depth. The functions take `Int` and `Bool` parameters by `read`, `var` or
`mut`, and structs by `read`, whose `Int` and `Bool` fields they may read,
and may declare `List[Int]` and `List[Bool]` locals, read their
elements, and change them: assign a whole list or one element, `append`
and `pop`. A body may call any of the functions, itself included, whatever
their names, with scalar arguments and with constructions of
`@fieldwise_init` structs or structs with eligible explicit initializers,
and the standard library's `len` of an `Int` or of a list local. The structs declare no destructor, and elaboration leaves
them as they are.

The body of every function, run from variables that bind its parameters
to cells, the caller's for a `mut` parameter, which two parameters share
only when both are `read`, is safe at some fuel when ordinary functions
and eligible initializers are safe at less fuel. Induction on fuel
establishes both guarantees together. The flow check of a function,
from the frame of its parameters, supplies the frame of its body and its final
locals to the interpreter's function-exit cleanup, and a `return` cleans
up the locals itself. The type phase's missing-return rule makes a body
that reaches its end belong to a function returning `None`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

variable {prog : Program}

/-- The parameters of every function of a source program have ordinary names. -/
theorem sourceParams_of_fun (p : SourceProgram) {fd : FunDecl} (mem : fd ∈ p.core.funs) :
    ∀ prm ∈ fd.params, isTempName prm.name = false := by
  have source := List.all_eq_true.mp (Bool.and_eq_true_iff.mp p.source).1 fd mem
  simp only [FunDecl.sourceSyntax, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at source
  exact fun prm mem => (source.1.1.2 prm mem).1

/-- A name that no pair of a list starts with is looked up in vain. -/
theorem lookup_absent {n : Name} {β : Type} : ∀ {l : List (Name × β)}, n ∉ l.map Prod.fst → l.lookup n = none
  | [], _ => rfl
  | (k, v) :: rest, out => by
    have ne : (n == k) = false := by
      simp only [beq_eq_false_iff_ne]
      exact fun eq => out (by simp [eq])
    simp only [List.lookup, ne]
    exact lookup_absent fun h => out (List.mem_cons_of_mem _ h)

/-- Among parameters of distinct names, the struct parameters name each
struct parameter with its type, and no other parameter. -/
theorem lookup_structParams (prog : Program) : ∀ (ps : List Param), (ps.map Param.name).Nodup →
    ∀ prm ∈ ps, ((ps.filter (structParam prog)).map fun q => (q.name, q.ty)).lookup prm.name =
      if structParam prog prm then some prm.ty else none
  | [], _, _, mem => nomatch mem
  | q :: rest, distinct, prm, mem => by
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
    have absent : ∀ n ∉ rest.map Param.name,
        ((rest.filter (structParam prog)).map fun q => (q.name, q.ty)).lookup n = none := by
      intro n out
      apply lookup_absent
      simp only [List.map_map, List.mem_map, List.mem_filter, not_exists, not_and]
      intro r inRest eq
      exact out (List.mem_map.mpr ⟨r, inRest.1, eq⟩)
    rcases List.mem_cons.mp mem with rfl | inRest
    · by_cases st : structParam prog prm = true
      · simp [st]
      · simp only [List.filter_cons, st, Bool.false_eq_true, ite_false]
        exact absent _ fresh
    · have other : prm.name ≠ q.name := fun eq => fresh (eq ▸ List.mem_map.mpr ⟨prm, inRest, rfl⟩)
      have skip := lookup_structParams prog rest distinct prm inRest
      by_cases st : structParam prog q = true
      · have ne : (prm.name == q.name) = false := by simpa using other
        simp only [List.filter_cons, st, ite_true, List.map_cons, List.lookup, ne]
        exact skip
      · simpa [List.filter_cons, st] using skip

end MojoGrimoire.Soundness
