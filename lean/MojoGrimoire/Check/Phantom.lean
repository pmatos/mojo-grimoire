import MojoGrimoire.Check.State

/-!
The state of a handler that no error reaches while others are raised (#1918). Its
statements are checked, but nothing has a value there.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The variable `v` in a handler that no error reaches while others are raised:
it holds nothing there, unless it is a `read` parameter in a register (`kept`). -/
def phantomState (kept : List Name) (v : VarState) : VarState :=
  if kept.contains v.name && v.access matches .readOnly | .alias .. then v
  else { v with uninit := [[]], moved := [], held := [], touched := [], pieces := [] }

/-- The state `s` in a handler that no error reaches while others are raised, or
that only an error of such a handler reaches: nothing has a value (`phantomState`). -/
def phantomOf (s : State) : State :=
  { s with vars := s.vars.map (phantomState s.kept), live := true, phantom := true }

/-- The parameters that the caller goes on using, in their order: each must have a
value where the function is left. Only a `mut` one can lose it, but in a handler
that no error reaches a `ref` one, or a `read` one that is not in a register, has
none either (#1918). -/
def State.keptParams (s : State) : List VarState :=
  s.vars.reverse.filter fun v => v.access == .mutable ||
    s.phantom && (v.access == .refParam || v.access == .readOnly && !s.kept.contains v.name)

end MojoGrimoire.Check
