import MojoGrimoireProofs.Check.ListElementWrite
import MojoGrimoireProofs.Soundness.ListStore
import MojoGrimoireProofs.Soundness.ScalarRead
import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ScalarWeaker
import MojoGrimoireProofs.Soundness.ScalarAssignCheck
import MojoGrimoireProofs.Soundness.ScalarPrintCheck
import MojoGrimoireProofs.Soundness.ListDeclCheck
import MojoGrimoireProofs.Soundness.ListIndexCheck
import MojoGrimoireProofs.Soundness.ScalarMutCheck
import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Check.ElementRead

/-! The index and the assigned expression supply a scalar list
element destination. This statement retains every existing binding. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck ScalarStmtCheck

/-- Looking up an element's type reads the frame and gives the type of
the receiver's elements. -/
theorem listElementTypeReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty}
    (i : Expr) (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    CheckReads (placeTy prog (.index (.var x) i)) s (· = u) := by
  intro c t s' ok
  rw [Check.placeTy_elem (s := {s with changes := c}) found list i] at ok
  cases ok
  exact ⟨rfl, rfl⟩

/-- The extra place-type check of a list element uses the ordinary
subscript type because a list has no struct getter. -/
theorem listElementTypeCheckReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty}
    (i : Expr) (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    CheckReads (do unless ← throughGetter prog (.index (.var x) i) do
      let _ ← placeTy prog (.index (.var x) i)) s (fun _ => True) := by
  intro c a s' ok
  rw [bindOk _ (Check.listAssignmentPath (prog := prog) (s := {s with changes := c}) i found list).2.2] at ok
  exact ((listElementTypeReads (prog := prog) i found list).bind fun _ _ => CheckReads.pure (post := fun _ => True) _ trivial) c a s' ok


/-- Assignment to a list element checks whether the enclosing variable
could be an Int. Since it is a list, that late index recheck is vacuous. -/
theorem skipListIndexRecheck {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty}
    (i : Expr) (k : Nat) (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    CheckReads (do
      if (← placeTy prog (.var x)) == .int then
        requireUnchanged prog (.var x) k
        recheckPlaces prog [i] [k]) s (fun _ => True) := by
  intro c a s' ok
  have ty : (placeTy prog (.var x)).run {s with changes := c} = .ok (.list u, {s with changes := c}) :=
    list ▸ Check.placeTy_found found
  rw [bindOk _ ty] at ok
  cases ok
  exact ⟨rfl, trivial⟩

end MojoGrimoire.Soundness
