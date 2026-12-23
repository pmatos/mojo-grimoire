import MojoGrimoireProofs.Check.ElaborationTempPrefix

/-!
A readable owned root can be destroyed with a strict drop. A whole read
allows arbitrary histories of held and touched fields. A successful
explicit copy on reachable flow supplies the necessary initialization
facts directly from its source check.
-/

namespace MojoGrimoire.Check.RootCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame

/-- All of a value may be read. Field writes may have changed the record of
which parts it holds and which enclosing parts it has touched. -/
def readable (x : Name) (t : Ty) (held touched : List Path) : VarState :=
  ⟨x,t,.owned,[],[],held,touched,[]⟩

theorem no_ancestor (hs : List Path) : above [] hs = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  cases p <;> simp [List.isPrefixOf]

theorem filter_none {α : Type} (xs : List α) : xs.filter (fun _ => false) = [] := by
  induction xs <;> simp [*]

theorem clear_all (prog : Program) (t : Ty) (hs : List Path) : initPart prog hs t [] = [] := by
  simp only [initPart,List.isPrefixOf,Bool.not_true,filter_none,List.find?_nil]
theorem whole_read_iff (uninit moved pieces : List Path) :
    (initialized uninit [] && !(moved ++ pieces).any ([].isPrefixOf ·)) = true ↔ uninit = [] ∧ moved = [] ∧ pieces = [] := by
  cases uninit <;> cases moved <;> cases pieces <;> simp [initialized,List.isPrefixOf]

theorem lookup_visible (x : Name) (s : State) (v : VarState) (seen : visible x s = some v) :
    (lookup x).run s = .ok (v,s) := by
  change s.vars.find? (·.name == x) = some v at seen
  simp [lookup,findVar,seen]; rfl

end MojoGrimoire.Check.RootCleanup
