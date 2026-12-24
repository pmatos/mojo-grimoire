import MojoGrimoireProofs.Soundness.CheckFunctions
import MojoGrimoireProofs.Soundness.ScalarFrame
import MojoGrimoireProofs.Soundness.StructArgs

/-!
Scalar, list and borrowed struct parameters give the starting frame of a
function. An initializer uses the same frame for its ordinary parameters
before adding the receiver.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- The names of the variables that a call binds are its parameters'. -/
theorem ParamCellsAt.names {parts} {params : List Param} {store : Array Value} {env : Env}
    (cells : ParamCellsAt parts prog params store env) : env.map Prod.fst = params.map Param.name := by
  apply List.ext_getElem (by simp [cells.length])
  intro i h1 h2
  have lt : i < (params.zip env).length := by simp [List.length_zip, cells.length] at h1 ⊢; omega
  have mem := List.getElem_mem (l := params.zip env) lt
  simp only [List.getElem_zip] at mem
  simpa using (cells.cells _ _ mem).1

end MojoGrimoire.Soundness
