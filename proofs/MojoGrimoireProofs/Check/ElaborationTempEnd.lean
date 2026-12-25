import MojoGrimoireProofs.Check.ElaborationRootCleanup

/-!
Each generated temporary declaration creates a distinct, visible blank
cell. Its value may change any other binding while leaving this cell
vacant. Filling it and ending it with an expression-boundary destruction
then produces the exact vacant, moved state.
-/

namespace MojoGrimoire.Check.RootCleanup

open MojoGrimoire.Core MojoGrimoire.Elab TempPrefixPreservation SlotPreservation ElaborationFrame

theorem issued_distinct {p : Program} {k : Nat} {out : Temps} (h : Allocates p (k,[]) out) : (out.2.map Prod.fst).Nodup := by
  induction h with
  | same => simp
  | @issue n cells before _ _ ty _ ih =>
    apply List.nodup_cons.mpr; refine ⟨?_,ih⟩
    intro mem
    obtain ⟨x,hit,eq⟩ := List.mem_map.mp mem
    have bound := before.bounded x hit
    omega
end MojoGrimoire.Check.RootCleanup
