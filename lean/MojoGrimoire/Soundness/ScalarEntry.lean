import MojoGrimoire.Core.Source
import MojoGrimoire.Soundness.ListElab

/-!
The entry point for the proof about a source program of functions with
list locals. Source names, and scalar types and lists of them, which need
no destruction, suffice to make the executable elaboration an identity on
the functions of this fragment, whose calls run no code of a struct, and
the fragment leaves its structs as they are.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Elab MojoGrimoire.Check

mutual
/-- A source statement of the fragment declares no destructor-owned slots:
a list of `Int`s or `Bool`s needs no destruction. -/
theorem declared_list_source {prog : Program} {L : List Name} (s : Stmt) (hs : listStmt prog L s = true) (src : s.IsSource) :
    declared s = [] := by
  match s with
  | .decl x t e =>
    have name := src.decl_name
    rcases listStmt_decl hs with ⟨-, u, es, rfl, -, elem, -⟩ | ⟨-, ty, -⟩
    · rcases elem with rfl | rfl <;> simp [declared, needsDrop, name]
    · rcases ty with rfl | rfl <;> simp [declared, needsDrop, name]
  | .ifElse c yes no =>
    simp only [listStmt, Bool.and_eq_true] at hs
    obtain ⟨⟨-, hy⟩, hn⟩ := hs
    obtain ⟨hcy, sn⟩ := Bool.and_eq_true_iff.mp src
    obtain ⟨_, sy⟩ := Bool.and_eq_true_iff.mp hcy
    simp [declared, declaredBlock_list_source yes hy sy, declaredBlock_list_source no hn sn,
      Check.union]
  | .whileLoop c body =>
    simp only [listStmt, Bool.and_eq_true] at hs
    exact declaredBlock_list_source body hs.2 (Bool.and_eq_true_iff.mp src).2
  | .pass | .assign .. | .print _ | .refDecl .. | .expr _ | .discard _ | .ret _
  | .drop _ | .dropIfPresent _ => rfl
termination_by structural s

/-- Neither the source locals of a block of the fragment nor those of its
nested blocks need a drop. -/
theorem declaredBlock_list_source {prog : Program} {L : List Name} (b : List Stmt) (hs : listBlock prog L b = true)
    (src : sourceBlock b = true) : declaredBlock b = [] := by
  match b with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨ss, sr⟩ := Bool.and_eq_true_iff.mp src
    simp [declaredBlock, declared_list_source s hs ss, declaredBlock_list_source rest hr sr,
      Check.union]
termination_by structural b
end

/-- The body of every function of a source program is a source block. -/
theorem sourceBlock_of_fun (p : SourceProgram) {fd : FunDecl} (mem : fd ∈ p.core.funs) :
    sourceBlock fd.body = true := by
  have source := List.all_eq_true.mp (Bool.and_eq_true_iff.mp p.source).1 fd mem
  simp only [FunDecl.sourceSyntax, Bool.and_eq_true] at source
  exact source.2

/-- Elaborating any source program of the fragment gives back the
identical program. No acceptance, execution or declaration-order
assumption is needed. -/
theorem elabProgram_list_source (p : SourceProgram) (h : ListFunctions p.core) :
    elabProgram p.core = p.core := by
  apply elabProgram_list p.core h
  intro fd mem
  exact declaredBlock_list_source fd.body (listFun_parts (h.2 fd mem).1).2.2.2 (sourceBlock_of_fun p mem)

end MojoGrimoire.Soundness
