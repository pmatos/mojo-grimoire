import MojoGrimoireProofs.Check.ElaborationTypeAlias
import MojoGrimoireProofs.Check.StateReads

/-!
What `ref r = p` and later reads of `r` ask of a place `p`: how the place
splits, what it resolves to through the variables, and which lookups change
nothing. `Check/RefFacts.lean` builds the facts about the binding on them.
-/

namespace MojoGrimoire.Check.RefFacts

open MojoGrimoire.Core TypeCleanup CallInput RootCleanup

/-- The places that `p` may be start from variables in scope that are no
references, when `p` starts from a variable in scope. -/
theorem Rooted.resolve {vars : List VarState} (rooted : Rooted vars) {p : Place} {v : VarState}
    (found : vars.find? (·.name == (splitPlace p).1) = some v) {o : Place} (mem : o ∈ resolvePlace vars p) :
    ∃ w, vars.find? (·.name == (splitPlace o).1) = some w ∧ ¬ w.access matches .alias .. := by
  cases access : v.access with
  | alias os ss m tmp =>
    rw [resolvePlace_alias found access] at mem
    obtain ⟨q, inOs, rfl⟩ := List.mem_map.mp mem
    rw [rebase_root]
    exact rooted _ _ os ss m tmp found access q inOs
  | _ =>
    rw [resolvePlace_plain fun w seen => by rw [found] at seen; cases seen; simp [access]] at mem
    cases List.mem_singleton.mp mem
    exact ⟨v, found, by simp [access]⟩

end MojoGrimoire.Check.RefFacts
