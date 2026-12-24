import MojoGrimoireProofs.Soundness.ScalarMain
import MojoGrimoireProofs.Soundness.SourceFragments
import MojoGrimoireProofs.Soundness.ListFunctionsV2
import MojoGrimoireProofs.Soundness.StructFunctionsV1Proof
import MojoGrimoireProofs.Soundness.Ended.Run

/-!
Soundness of the programs of the three fragments that source text can give
(`SourceShape`). Each accepted one, run as it is written, ends as a sound
program may. The elaborator adds the ends of values to a program. The
programs whose ends pass the check of `Soundness.Ended` are sound with them
as well.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

variable {p : SourceProgram}

/-- Accepted programs of scalar functions are sound as they are written. -/
theorem ScalarFunctions.written (fragment : ScalarFunctions p.core) (source : SourceShape p.core)
    (accepted : checkProgram p.core = .ok ()) (fuel depth : Nat) : Allowed (runMain p.core fuel depth) :=
  runOpWritten p (fragment.lists.ops source) source.plain accepted fuel depth

/-- Accepted programs of functions with local lists are sound as they are written. -/
theorem ListFunctions.v2.written (fragment : ListFunctions.v2 p.core) (source : SourceShape p.core)
    (accepted : checkProgram p.core = .ok ()) (fuel depth : Nat) : Allowed (runMain p.core fuel depth) :=
  runOpWritten p (fragment.ops source) source.plain accepted fuel depth

/-- Accepted programs of functions with struct parameters are sound as they are written. -/
theorem StructFunctions.v1.written (fragment : StructFunctions.v1 p.core) (source : SourceShape p.core)
    (accepted : checkProgram p.core = .ok ()) (fuel depth : Nat) : Allowed (runMain p.core fuel depth) :=
  runOpWritten p (StructFunctions.v1.ops fragment source) source.plain accepted fuel depth

/-- Accepted programs of scalar functions whose ends pass the check are sound
after elaboration. -/
theorem ScalarFunctions.elaborated (fragment : ScalarFunctions p.core) (source : SourceShape p.core)
    (accepted : checkProgram p.core = .ok ()) (ends : Ended.program (elaborateSource p).core = true) (fuel depth : Nat) :
    Allowed (runMain (elaborateSource p).core fuel depth) :=
  allowed_elaborated ends (fragment.written source accepted) fuel depth

/-- Accepted programs of functions with local lists whose ends pass the check
are sound after elaboration. -/
theorem ListFunctions.v2.elaborated (fragment : ListFunctions.v2 p.core) (source : SourceShape p.core)
    (accepted : checkProgram p.core = .ok ()) (ends : Ended.program (elaborateSource p).core = true) (fuel depth : Nat) :
    Allowed (runMain (elaborateSource p).core fuel depth) :=
  allowed_elaborated ends (fragment.written source accepted) fuel depth

/-- Accepted programs of functions with struct parameters whose ends pass the
check are sound after elaboration. -/
theorem StructFunctions.v1.elaborated (fragment : StructFunctions.v1 p.core) (source : SourceShape p.core)
    (accepted : checkProgram p.core = .ok ()) (ends : Ended.program (elaborateSource p).core = true) (fuel depth : Nat) :
    Allowed (runMain (elaborateSource p).core fuel depth) :=
  allowed_elaborated ends (fragment.written source accepted) fuel depth

end MojoGrimoire.Soundness
