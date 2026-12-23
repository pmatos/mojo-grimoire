import MojoGrimoireProofs.Check.ElaborationDropIndexStep
import MojoGrimoireProofs.Check.CallCases
import MojoGrimoireProofs.Check.PlaceCases

/-!
What checking an element `xs[i]` of a list variable `xs` does, one
function of the checker at a time. The place has the type of the list's
elements, and reading it needs the whole list initialized: the checker
follows no single element. In the type and flow phases, with not every
check on, checking the place's indices is checking `i` as an index of a
list, and nothing more. A
proof elsewhere reaches these functions through the lemmas here
(ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core CallInput TypeCleanup RootCleanup ElaborationFrame

/-- A variable has its declared type. -/
theorem placeTy_found {prog : Program} {s : State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) : (placeTy prog (.var x)).run s = .ok (v.ty, s) := by
  rw [placeTy_var, StateT.run_bind, lookup_visible x s v found]
  rfl

/-- An element `p[i]` of a place has the type of the elements of the
place's type. -/
theorem placeTy_index_of {prog : Program} {s : State} {p : Place} {t u : Ty}
    (base : (placeTy prog p).run s = .ok (t, s)) (elem : indexedOf t = .ok u) (i : Expr) :
    (placeTy prog (.index p i)).run s = .ok (u, s) := by
  rw [placeTy_index, StateT.run_bind, base]
  change (placeTy.liftM (indexedOf t)).run s = _
  rw [elem]
  rfl

/-- An element of a list variable has the type of the list's elements. -/
theorem placeTy_elem {prog : Program} {s : State} {x : Name} {v : VarState} {u : Ty}
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) (i : Expr) :
    (placeTy prog (.index (.var x) i)).run s = .ok (u, s) :=
  placeTy_index_of (list ▸ placeTy_found found) rfl i

/-- A read that succeeds and keeps the state on every state can be dropped
from a sequence. -/
theorem bind_const_readonly {α β : Type} {act : CheckM α} {rest : CheckM β}
    (ro : ∀ s, ∃ a, act.run s = .ok (a, s)) : act >>= (fun _ => rest) = rest := by
  funext s
  obtain ⟨a, h⟩ := ro s
  change (act >>= fun _ => rest).run s = rest.run s
  rw [StateT.run_bind, h]
  rfl

end MojoGrimoire.Check
