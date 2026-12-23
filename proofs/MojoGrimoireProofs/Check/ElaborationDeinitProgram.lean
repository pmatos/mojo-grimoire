import MojoGrimoireProofs.Check.ElaborationManagedProgram
import MojoGrimoireProofs.Check.ElaborationDeinitEntry
import MojoGrimoireProofs.Check.ElaborationPassBody
import MojoGrimoireProofs.Check.ElaborationDecl
import MojoGrimoireProofs.Check.EnvCases
import MojoGrimoireProofs.Check.ElaborationReceiverAccepted

/-!
Direct checking of a source program whose structs may declare an explicit
destructor of `pass` statements. Elaboration drops each field of `self`
that needs a drop before such a body, as a slot of its own. Functions and
methods are the pass-only bodies of `ManagedProgramPreservation`, and
initializers stay implicit. All three tiers validate the generated
program itself.
-/

namespace MojoGrimoire.Check.ReceiverPreservation

open MojoGrimoire.Core MojoGrimoire.Elab
open ValidationPreservation FunctionExitPreservation PassBodyPreservation ManagedProgramPreservation

/-- Pass-only functions and methods, implicit initializers, and destructors
that are implicit or consist of `pass` statements. -/
structure DeinitPassProgram (p : Program) : Prop where
  free : ∀ fd ∈ p.funs, PassFunction fd
  methods : ∀ sd ∈ p.structs, ∀ fd ∈ sd.methods, PassFunction fd
  implicitInit : ∀ sd ∈ p.structs, sd.init = none
  deinits : ∀ sd ∈ p.structs, ∀ b, sd.deinit = some b → ∃ n, b = passes n

end MojoGrimoire.Check.ReceiverPreservation
