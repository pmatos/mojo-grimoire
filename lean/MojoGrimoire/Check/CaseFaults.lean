import MojoGrimoire.Core.Pattern
import MojoGrimoire.Check.Errors

/-!
The errors of the patterns and cases that the model finds wrong while it reads
them (#1810).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The error that a program with the fault is rejected for. -/
def _root_.MojoGrimoire.Core.CaseFault.error : CaseFault → CheckError
  | .pattern what => .invalidPattern what
  | .member t x => .unknownAttribute t x
  | .value x => .valueAsType x
  | .type x => .invalidType (.struct x)
  | .untyped => .caseWithoutType
  | .unreferable => .escapingReference "ref"

end MojoGrimoire.Check
