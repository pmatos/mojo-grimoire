import MojoGrimoireProofs.Soundness.ListValueElab

/-!
The types of a function's list locals while the elaborator walks its body:
each statement of the fragment keeps the names of list locals bound to
lists of `Int`s or `Bool`s.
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

end MojoGrimoire.Soundness
