import MojoGrimoire.Soundness.RefScalars

/-!
A read through a reference to an `Int` or a `Bool` in the scalar frame.
A reference into a whole variable `y` is bound where `y`'s binding points
(`RefFrame`); `y` is in scope and no reference, and has the reference's
type (`PositionalRooted`, `ScalarFrame.refRoot`). So `y` has a cell of
that type (`ScalarFrame.refCell`), and where `y` is initialized, reading the
reference gives the scalar in `y`'s cell as a value, its operand is `y`'s
place, and nothing changes (`refVarRuns`). A later operand may change the
cell before the operand is read; the operand is then read from the cell
as it is then.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- In a frame, a reference into a whole variable `y` is bound at `y`'s
own reference, and `y` is in scope, no reference, and of the reference's
type. -/
theorem ScalarFrame.refRoot {prog : Program} {store : Array Value} {vars : List VarState} {env : Env}
    (frame : ScalarFrame prog store vars env) {x y : Name} {v : VarState} {m sub : Bool}
    (found : vars.find? (·.name == x) = some v) (access : v.access = .alias [.var y] m sub false) :
    ∃ b w, env.lookup x = some b ∧ At env (.var y) b.ref ∧ vars.find? (·.name == y) = some w ∧
      ScalarAccess w.access ∧ w.ty = v.ty := by
  obtain ⟨b, bound, o, mem, at_⟩ := frame.refs.origins x v [.var y] m sub found access
  rw [List.mem_singleton.mp mem] at at_
  obtain ⟨w, root, notAlias⟩ := frame.refs.rooted x v [.var y] m sub false found access (.var y)
    (List.mem_singleton_self _)
  replace root : vars.find? (·.name == y) = some w := by simpa [splitPlace] using root
  refine ⟨b, w, bound, at_, root, Classical.byContradiction fun plain => ?_,
    frame.positional.rootTy frame.distinct found access root⟩
  obtain ⟨_, -, ⟨os, m', sub', tmp, alias⟩, -⟩ := frame.refBindings w (List.mem_of_find?_eq_some root) plain
  exact notAlias (by rw [alias])

/-- In a frame, a reference to an `Int` or a `Bool` into a whole variable
`y` has a binding that it does not own, at the root of `y`'s cell, which
holds a scalar of the reference's type where `y` is initialized. -/
theorem ScalarFrame.refCell {prog : Program} {store : Array Value} {vars : List VarState} {env : Env}
    (frame : ScalarFrame prog store vars env) {x y : Name} {v : VarState} {m sub : Bool}
    (found : vars.find? (·.name == x) = some v) (access : v.access = .alias [.var y] m sub false)
    (scalar : v.ty = .int ∨ v.ty = .bool) :
    ∃ b w loc cell, env.lookup x = some b ∧ b.owned = false ∧ b.ref = ⟨loc, []⟩ ∧
      store[loc]? = some cell ∧ vars.find? (·.name == y) = some w ∧
      (initialized w.uninit [] = true → ScalarValue v.ty cell) := by
  obtain ⟨b, w, bound, origin, root, plain, ty⟩ := frame.refRoot found access
  have nameW : w.name = y := eq_of_beq (List.find?_some (p := fun u : VarState => u.name == y) root)
  have nameV : v.name = x := eq_of_beq (List.find?_some (p := fun u : VarState => u.name == x) found)
  obtain ⟨loc, cell, held, slot, ok⟩ := frame.lookup (List.mem_of_find?_eq_some root) plain (ty ▸ scalar)
  rw [nameW] at held
  have notPlain : ¬ ScalarAccess v.access := fun h => by rw [access] at h; rcases h with h | h | h <;> cases h
  obtain ⟨b', bound', -, owned, -⟩ := frame.refBindings v (List.mem_of_find?_eq_some found) notPlain
  rw [nameV, bound] at bound'
  cases bound'
  exact ⟨b, w, loc, cell, bound, owned, origin.var_ref held, slot, root,
    fun init => ty ▸ (ok.full init).toScalar (ty ▸ scalar)⟩

/-- *Reading through a reference in the frame.* A reference to an `Int`
or a `Bool` into a whole variable `y` that is initialized reads as `y`
does: from every store where the frame holds, its value is the scalar in
`y`'s cell, its operand is `y`'s place, and nothing changes. -/
theorem refVarRuns {prog : Program} {vars : List VarState} {env : Env} {x y : Name} {v : VarState}
    {m sub : Bool} (found : vars.find? (·.name == x) = some v)
    (access : v.access = .alias [.var y] m sub false) (scalar : v.ty = .int ∨ v.ty = .bool)
    (init : ∀ w, vars.find? (·.name == y) = some w → initialized w.uninit [] = true) :
    ScalarRuns prog vars env (.place (.var x)) v.ty := by
  intro fuel mach _ frame
  obtain ⟨b, w, bound, origin, root, plain, ty⟩ := frame.refRoot found access
  have name : w.name = y := eq_of_beq (List.find?_some (p := fun u : VarState => u.name == y) root)
  obtain ⟨loc, cell, held, slot, ok⟩ := frame.lookup (List.mem_of_find?_eq_some root) plain (ty ▸ scalar)
  rw [name] at held
  have typed : ScalarValue v.ty cell := ty ▸ (ok.full (init w root)).toScalar (ty ▸ scalar)
  exact readRefVar bound origin held slot rfl typed prog fuel

end MojoGrimoire.Soundness
