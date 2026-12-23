import MojoGrimoireProofs.Check.ElaborationEntry
import MojoGrimoireProofs.Check.ElaborationOriginTypes
import MojoGrimoireProofs.Check.ElaborationTempAllocation
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import MojoGrimoireProofs.Check.EnvCases

/-!
Every immediate temporary-declaration prefix for an accepted source program passes the real block checker in the explicit program’s declaration environment. The exact store contains fresh blank cells and determines the check that remains for the rewritten statement.
-/

namespace MojoGrimoire.Check.TempPrefixPreservation

open MojoGrimoire.Core MojoGrimoire.Elab

/-- The state has no previously declared hidden name at or beyond this counter. -/
def FreshFrom (start : Nat) (s : State) : Prop :=
  ∀ k, start ≤ k → ∀ v ∈ s.vars, v.name ≠ tempName k

theorem fresh_source_params (fd : FunDecl) (source : fd.sourceSyntax = true) (start : Nat) (s : State)
    (params : s.vars = fd.params.reverse.map paramState) : FreshFrom start s := by
  intro k _ v mem eq
  rw [params] at mem
  obtain ⟨prm, pm, rfl⟩ := List.mem_map.mp mem
  simp only [FunDecl.sourceSyntax,Bool.and_eq_true] at source
  have flags := List.all_eq_true.mp source.1.1.2 prm (List.mem_reverse.mp pm)
  simp only [EntryPreservation.paramName] at eq
  simp [eq,isTempName_tempName] at flags

theorem push_after (m : CheckM Unit) (v : VarState) (s t : State) (ok : m.run s = .ok ((),t)) :
 (do m; modify (fun (st : State) => {st with vars := v :: st.vars})).run s = .ok ((),{t with vars := v :: t.vars}) := by
  rw [StateT.run_bind,ok]
  rfl

/-- The immediate prefix for this statement ends with precisely one statement,
which may itself contain nested blocks and their prefixes. -/
def HasPrefix (p : Program) (start : Nat) (stmts : List Stmt) :=
  ∃ (out : Temps) (lowered : Stmt), Allocates p (start,[]) out ∧ stmts = tempDecls out.2 ++ [lowered]

theorem raw_prefix (p : Program) (k : Nat) (st : Stmt) : HasPrefix p k [st] := ⟨(k,[]),st,.same,rfl⟩

end MojoGrimoire.Check.TempPrefixPreservation
