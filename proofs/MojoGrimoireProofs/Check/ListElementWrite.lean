import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Check.StmtCases
import MojoGrimoireProofs.Check.RefFacts

/-! An assignment to a list element uses
the ordinary place path after validating its index and the receiver.
Integer subscript and struct getter rules cannot select this path. -/

namespace MojoGrimoire.Check
open MojoGrimoire.Core TypeCleanup

/-- A list element is writable through the ordinary place path. Its
base provides neither a struct getter nor a setter-only subscript. -/
theorem listAssignmentPath {prog : Program} {s : State} {x : Name} {v : VarState} {u : Ty} (i : Expr)
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    let p : Place := .index (.var x) i
    (rejectSetterOnly prog p).run s = .ok ((), s) ∧
      (valueSubscript prog p).run s = .ok (none, s) ∧
      (throughGetter prog p).run s = .ok (false, s) := by
  have typed : (placeTy prog (.var x)).run s = .ok (.list u, s) := list ▸ placeTy_found found
  have tried : (tryCatch (placeTy prog (.var x)) fun _ => pure .unknown).run s = .ok (.list u, s) := by
    change Except.tryCatch ((placeTy prog (.var x)).run s) _ = _
    rw [typed]
    rfl
  dsimp only
  constructor
  · rw [rejectSetterOnly, rejectSetterOnly, pure_bind, StateT.run_bind, tried]
    rfl
  constructor
  · unfold valueSubscript
    simp only [StateT.run_bind, typed]
    rfl
  · rw [throughGetter]
    rw [StateT.run_bind, tried]
    rfl

/-- A place on a local variable resolves to that place when there is no
reference binding at its root. -/
theorem resolvePlace_local {vars : List VarState} {p : Place} {v : VarState}
    (found : vars.find? (·.name == (splitPlace p).1) = some v)
    (notAlias : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp) : resolvePlace vars p = [p] := by
  apply RefFacts.resolvePlace_plain
  intro candidate same
  rw [found] at same
  cases same
  cases access : v.access with
  | alias os m sub tmp => exact (notAlias os m sub tmp access).elim
  | _ => simp

/-- A subscript of a variable in scope is no subscript of a prelude name,
so rejecting it as an assignment target passes. -/
theorem rejectSubscriptTarget_found {prog : Program} {s : State} {x : Name} {v : VarState} (i : Expr)
    (found : s.vars.find? (·.name == x) = some v) :
    (rejectSubscriptTarget prog (.index (.var x) i)).run s = .ok ((), s) := by
  have find : (findVar x).run s = .ok (s.vars.find? (·.name == x), s) := rfl
  have root : indexRoot (.index (.var x) i) = some x := by simp [indexRoot]
  unfold rejectSubscriptTarget
  simp only [root]
  rw [bind_value find, found]
  rfl

end MojoGrimoire.Check
