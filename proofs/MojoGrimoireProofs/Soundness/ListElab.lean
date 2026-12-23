import MojoGrimoireProofs.Soundness.ListValueElab

/-!
Elaboration preserves every function of the fragment whose locals have
source names and whose calls run no code of a struct, and so every source
program of them, whose structs the fragment leaves as they are. A list of
`Int`s or `Bool`s needs no destruction (`needsDrop`), so a list
declaration, like a scalar one, owns no slot
that a drop destroys, and its literal of scalar elements, which makes no
call with a temporary origin and keeps its elements, elaborates to
itself. The statements of the scalar fragment elaborate to themselves as
`MojoGrimoire.Soundness.ScalarElab` shows of their expressions, and both
passes preserve branches and loop bodies. A hidden temporary, recognizable
by its reserved name, can own a slot even at scalar type, so the theorems
about functions and programs state the slot condition explicitly.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Elab

/-- The declarations allowed by this statement grammar still allocate
only lists of scalar elements under their list-local names. -/
theorem ListLocalTypes.afterStmt {L R : List Name} {P : List (Name × Ty)} {env : TyEnv}
    (locals : ListLocalTypes L env) (prog : Program) (slots : Slots) (s : Stmt)
    (shape : opStmt prog L R P s = true) : ListLocalTypes L (Elab.scopeAfter prog slots env s).2 := by
  apply locals.scopeAfter
  · rintro x e rfl
    obtain ⟨-, -, -, out, -⟩ := opStmt_refDecl shape
    exact out
  · rintro x t init rfl named
    rcases (opStmt_decl shape).2 with ⟨-, literal | blank⟩ | ⟨out, -⟩
    · obtain ⟨u, _, rfl, -, ty, -, -⟩ := opListInit_parts literal
      exact ⟨u, rfl, ty⟩
    · obtain ⟨u, rfl, -, ty⟩ := opBlankListDecl_parts blank
      exact ⟨u, rfl, ty⟩
    · exact (out named).elim

/-- Scalar parameters and `read` struct parameters own no slot that a drop
destroys: a struct parameter is not `var`. -/
theorem ownedParams_struct {prog : Program} {params : List Param}
    (each : ∀ prm ∈ params, scalarParam prm = true ∨ structParam prog prm = true) :
    ownedParams params = [] := by
  simp only [ownedParams, paramSlots, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro prm mem
  rcases each prm mem with h | h
  · rcases (scalarParam_parts h).2 with t | t <;> simp [t, needsDrop]
  · simp only [structParam, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1]

end MojoGrimoire.Soundness
