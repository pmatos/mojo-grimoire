import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-! Source programs exercising borrowed list arguments. -/

namespace MojoGrimoireTest.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Keep source rejections, and only run an accepted program after
validating its elaboration. -/
def listCallOutcome (fuel : Nat) (text : String) : Option Outcome := do
  let p ← (MojoGrimoire.Parse.parse text).toOption
  let source ← SourceProgram.ofCore? p
  match checkSource source with
  | .error r => return .rejected r
  | .ok ir =>
    let _ ← (checkElaborated ir).toOption
    return runMain ir.core fuel

end MojoGrimoireTest.Soundness
