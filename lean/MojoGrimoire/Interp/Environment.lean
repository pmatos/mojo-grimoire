import MojoGrimoire.Interp.ForeignResult

/-!
The variables of the environment whose text lies in the program's own memory (#2086).
C's `putenv` keeps the address that it gets, and so what the program writes there later
changes the variable, its name included. `getenv` gives an address in such a text.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The name and the value that the text `NAME=value` gives. -/
def variableOf (text : String) : Option (String × String) :=
  match text.splitOn "=" with
  | x :: v :: vs => some (x, "=".intercalate (v :: vs))
  | _ => none

/-- Reads again each variable whose text lies in memory. -/
def readVariables : EvalM Unit := do
  for (x, address) in (← foreignState).variables do
    let now := variableOf (← programText (← textAt address) "a variable")
    modify fun m => { m with system := m.system.map fun s =>
      { s with
        environment := now.toList ++ s.environment.filter (·.1 != x)
        foreign.variables := s.foreign.variables.map fun e => if e.2 == address then ((now.map (·.1)).getD "", address) else e } }

/-- Forgets where the text of the variable `x` lies. -/
def releaseVariable (x : String) : EvalM Unit :=
  changeForeign fun s => { s with variables := s.variables.filter (·.1 != x) }

/-- Makes the text at `address` that of the variable `x`. -/
def keepVariable (x : String) (address : Nat) : EvalM Unit := do
  releaseVariable x
  changeForeign fun s => { s with variables := (x, address) :: s.variables }

end MojoGrimoire.Interp
