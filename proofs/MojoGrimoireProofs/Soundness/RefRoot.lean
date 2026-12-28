import MojoGrimoireProofs.Soundness.ScalarFrame

/-!
Where a reference to an `Int` or a `Bool` into a whole variable points in
the scalar frame. A reference that lies at a variable is bound at that
variable's own reference (`At.var_ref`). A reference into a whole variable
`y` is bound where `y`'s binding points (`RefFrame`); `y` is in scope, no
reference, of the reference's type (`ScalarFrameAt.refRoot`), and a variable
that may change when the reference may be changed through
(`PositionalRooted.rootMutable`). So `y` has a cell of that type, which
holds a scalar where `y` is initialized, and `y` and the reference are
both bound at its root (`ScalarFrame.refCell`). Reads (`RefRead`), writes
(`RefWrite`) and the arguments of a call passed `mut` (`ScalarArgs`) use
these facts.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A reference that lies at a variable is that variable's own reference. -/
theorem At.var_ref {env : Env} {y : Name} {r : Ref} {c : Binding} (origin : At env (.var y) r)
    (held : env.lookup y = some c) : r = c.ref := by
  cases origin with
  | var found => rw [held] at found; cases found; rfl

/-- In a frame, a reference into a whole variable `y` is bound at `y`'s
own reference, and `y` is in scope, no reference, and of the reference's
type. -/
theorem ScalarFrameAt.refRoot {parts} {prog : Program} {store : Array Value} {vars : List VarState} {env : Env}
    (frame : ScalarFrameAt parts prog store vars env building) {x y : Name} {v : VarState} {ss : List Shape} {m : Bool}
    (found : vars.find? (·.name == x) = some v) (access : v.access = .alias [.var y] ss m false) :
    ∃ b w, env.lookup x = some b ∧ At env (.var y) b.ref ∧ vars.find? (·.name == y) = some w ∧
      ScalarAccess w.access ∧ w.ty = v.ty := by
  cases building
  case true =>
    obtain ⟨_, _, out, -⟩ := frame.refBindings v (List.mem_of_find?_eq_some found)
      (fun h => h.notAlias _ _ _ _ access)
    rw [access] at out
    cases out
  obtain ⟨b, bound, o, mem, at_⟩ := frame.refs.origins x v [.var y] ss m found access
  rw [List.mem_singleton.mp mem] at at_
  obtain ⟨w, root, notAlias⟩ := frame.refs.rooted x v [.var y] ss m false found access (.var y)
    (List.mem_singleton_self _)
  replace root : vars.find? (·.name == y) = some w := by simpa [splitPlace] using root
  refine ⟨b, w, bound, at_, root, Classical.byContradiction fun plain => ?_,
    frame.positional.rootTy frame.distinct found access root⟩
  obtain ⟨_, -, ⟨os, m', ss', tmp, alias⟩, -⟩ := frame.refBindings w (List.mem_of_find?_eq_some root) plain
  exact notAlias (by rw [alias])

/-- In a frame, a reference to an `Int` or a `Bool` into a whole variable
`y` has a binding that it does not own and writes through, at the root of
`y`'s cell. `y` is bound there too, and the cell holds a scalar of the
reference's type where `y` is initialized. -/
theorem ScalarFrame.refCell {prog : Program} {store : Array Value} {vars : List VarState} {env : Env}
    (frame : ScalarFrame prog store vars env building) {x y : Name} {v : VarState} {ss : List Shape} {m : Bool}
    (found : vars.find? (·.name == x) = some v) (access : v.access = .alias [.var y] ss m false)
    (scalar : v.ty = .int ∨ v.ty = .bool) :
    ∃ b w loc cell, env.lookup x = some b ∧ b.owned = false ∧ b.alias = true ∧ b.ref = ⟨loc, []⟩ ∧
      store[loc]? = some cell ∧ vars.find? (·.name == y) = some w ∧ w.name = y ∧
      (∃ conv, env.lookup y = some (varBinding loc w conv)) ∧
      (initialized w.uninit [] = true → ScalarValue v.ty cell) := by
  obtain ⟨b, w, bound, origin, root, plain, ty⟩ := frame.refRoot found access
  have nameW : w.name = y := eq_of_beq (List.find?_some (p := fun u : VarState => u.name == y) root)
  have nameV : v.name = x := eq_of_beq (List.find?_some (p := fun u : VarState => u.name == x) found)
  obtain ⟨loc, cell, ⟨_, held⟩, slot, ok⟩ := frame.lookup (List.mem_of_find?_eq_some root) plain (ty ▸ scalar)
  rw [nameW] at held
  have notPlain : ¬ ScalarAccess v.access := fun h => h.notAlias _ _ _ _ access
  obtain ⟨b', bound', extra⟩ := frame.refBindings v (List.mem_of_find?_eq_some found) notPlain
  have through : b'.owned = false ∧ b'.alias = true := by
    cases building with
    | false => exact extra.2
    | true => have h := extra.1; rw [access] at h; cases h
  rw [nameV, bound] at bound'
  cases bound'
  exact ⟨b, w, loc, cell, bound, through.1, through.2, origin.var_ref held, slot, root, nameW, ⟨_, held⟩,
    fun init => ty ▸ (ok.full init).toScalar (ty ▸ scalar)⟩

end MojoGrimoire.Soundness
