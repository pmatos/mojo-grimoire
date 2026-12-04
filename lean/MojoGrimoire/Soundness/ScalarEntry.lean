import MojoGrimoire.Core.Source
import MojoGrimoire.Soundness.ScalarElab

/-!
The entry point for the proof about a source program with one scalar main.
Source names and scalar types suffice to make the executable elaboration
an identity on this fragment.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Elab MojoGrimoire.Check

mutual
/-- A scalar source statement declares no destructor-owned slots. -/
theorem declared_scalar_source (s : Stmt) (hs : scalarStmt s = true) (src : s.IsSource) :
    declared s = [] := by
  match s with
  | .decl x t e =>
    have name := src.decl_name
    obtain ⟨ht, _⟩ := Bool.and_eq_true_iff.mp hs
    rcases Bool.or_eq_true_iff.mp ht with h | h <;> simp only [beq_iff_eq] at h <;>
      subst t <;> simp [declared, needsDrop, name]
  | .ifElse c yes no =>
    obtain ⟨hc, hn⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨_, hy⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hcy, sn⟩ := Bool.and_eq_true_iff.mp src
    obtain ⟨_, sy⟩ := Bool.and_eq_true_iff.mp hcy
    simp [declared, declaredBlock_scalar_source yes hy sy, declaredBlock_scalar_source no hn sn,
      Check.union]
  | .whileLoop c body =>
    exact declaredBlock_scalar_source body (Bool.and_eq_true_iff.mp hs).2 (Bool.and_eq_true_iff.mp src).2
  | .pass | .assign .. | .print _ | .refDecl .. | .expr _ | .discard _ | .ret _
  | .drop _ | .dropIfPresent _ => rfl
termination_by structural s

/-- Neither the scalar source locals of a block nor those of its nested blocks need a drop. -/
theorem declaredBlock_scalar_source (b : List Stmt) (hs : scalarBlock b = true)
    (src : sourceBlock b = true) : declaredBlock b = [] := by
  match b with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨ss, sr⟩ := Bool.and_eq_true_iff.mp src
    simp [declaredBlock, declared_scalar_source s hs ss, declaredBlock_scalar_source rest hr sr,
      Check.union]
termination_by structural b
end

/-- Elaborating any scalar source main gives back the identical program.
No acceptance, execution or declaration-order assumption is needed. -/
theorem elabProgram_scalar_source (p : SourceProgram) (h : ScalarMain p.core) :
    elabProgram p.core = p.core := by
  apply elabProgram_scalar p.core h
  obtain ⟨_, body, fs, hb⟩ := h
  intro fd mem
  rw [fs] at mem
  simp only [List.mem_singleton] at mem
  subst fd
  have source := (Bool.and_eq_true_iff.mp p.source).1
  simp only [fs, List.all_cons, List.all_nil, Bool.and_true] at source
  exact declaredBlock_scalar_source body hb (Bool.and_eq_true_iff.mp source).2

end MojoGrimoire.Soundness
