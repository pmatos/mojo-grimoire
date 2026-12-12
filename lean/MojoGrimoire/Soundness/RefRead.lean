import MojoGrimoire.Soundness.RefScalars

/-!
A read through a reference to an `Int` or a `Bool` in the scalar frame.
A reference into a whole variable `y` is bound at `y`'s own reference,
and `y` has a cell of the reference's type (`RefRoot`). Where `y` is
initialized, reading the reference gives the scalar in `y`'s cell as a
value, its operand is `y`'s place, and nothing changes (`refVarRuns`). A later operand may change the
cell before the operand is read; the operand is then read from the cell
as it is then.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- *Reading through a reference in the frame.* A reference to an `Int`
or a `Bool` into a whole variable `y` that is initialized reads as `y`
does: from every store where the frame holds, its value is the scalar in
`y`'s cell, its operand is `y`'s place, and nothing changes. -/
theorem refVarRuns {prog : Program} {vars : List VarState} {env : Env} {x y : Name} {v : VarState}
    {m sub : Bool} (found : vars.find? (·.name == x) = some v)
    (access : v.access = .alias [.var y] m sub false) (scalar : v.ty = .int ∨ v.ty = .bool)
    (init : ∀ w, vars.find? (·.name == y) = some w → initialized w.uninit [] = true) :
    ScalarRuns prog vars env (.place (.var x)) v.ty := by
  intro building fuel mach _ frame
  obtain ⟨b, w, bound, origin, root, plain, ty⟩ := frame.refRoot found access
  have name : w.name = y := eq_of_beq (List.find?_some (p := fun u : VarState => u.name == y) root)
  obtain ⟨loc, cell, held, slot, ok⟩ := frame.lookup (List.mem_of_find?_eq_some root) plain (ty ▸ scalar)
  rw [name] at held
  have typed : ScalarValue v.ty cell := ty ▸ (ok.full (init w root)).toScalar (ty ▸ scalar)
  exact readRefVar bound origin held slot rfl typed prog fuel

end MojoGrimoire.Soundness
