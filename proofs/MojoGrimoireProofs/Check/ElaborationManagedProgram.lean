import MojoGrimoireProofs.Check.ElaborationValidation
import MojoGrimoireProofs.Check.ElaborationPassBody
import MojoGrimoireProofs.Check.ElaborationFold

/-!
Direct checking of a source program with any number of managed parameter
destructions. The program can contain arbitrary struct field types, multiple
methods and functions, and nontrivial declaration metadata. Each ordinary
function or method body contains zero or more `pass` statements. Structs
use their implicit initializers and destructors. All three executable tiers
validate the generated program itself.
-/

namespace MojoGrimoire.Check.ManagedProgramPreservation

open MojoGrimoire.Core MojoGrimoire.Elab
open ValidationPreservation FunctionExitPreservation PassBodyPreservation

structure PassFunction (fd : FunDecl) : Prop where
  body : ∃ n, fd.body = passes n
  value : fd.origin = none
  ordinary : ∀ a ∈ fd.params, a.conv ≠ .out

structure PassProgram (p : Program) : Prop where
  free : ∀ fd ∈ p.funs, PassFunction fd
  methods : ∀ sd ∈ p.structs, ∀ fd ∈ sd.methods, PassFunction fd
  implicitInit : ∀ sd ∈ p.structs, sd.init = none
  implicitDeinit : ∀ sd ∈ p.structs, sd.deinit = none

abbrev EqualBodies (a b : BodyCheck) := ∀ ph st, ph ≠ .inst → b ph st = a ph st

end MojoGrimoire.Check.ManagedProgramPreservation
