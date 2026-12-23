import MojoGrimoireProofs.Soundness.ScalarFunctions

/-! A nested receiver populated through a fieldwise construction, a
mutable scalar parameter, and reads of previously written fields. -/

namespace MojoGrimoireTest.Soundness.InitializerBody

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def x : Param := ⟨.mutable, "x", .int⟩
private def payload : Place := .field (.var "self") "payload"
private def count : Place := .field (.var "self") "n"

end MojoGrimoireTest.Soundness.InitializerBody
