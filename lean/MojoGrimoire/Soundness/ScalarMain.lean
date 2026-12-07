import MojoGrimoire.Soundness.ScalarFunctions

/-!
Soundness for the first source fragment. All accepted scalar mains run on
the actual elaborator and interpreter at every fuel and available stack
depth. A single scalar main is one program of scalar functions, so the
result follows from the soundness of that wider fragment.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

/-- The entire scalar fragment is sound for every interpreter fuel and stack depth. -/
theorem runScalarMain (p : SourceProgram) (fragment : ScalarMain p.core)
    (accepted : checkProgram p.core = .ok ()) (fuel depth : Nat) :
    Allowed (runMain (elaborateSource p).core fuel depth) :=
  runStructFunctions p fragment.functions.lists.structs accepted fuel depth

/-- The first-fragment instance of the whole-language source soundness statement. -/
theorem soundScalarMain : SoundOnSource ScalarMain :=
  fun p fragment accepted fuel => runScalarMain p fragment accepted fuel _

end MojoGrimoire.Soundness
