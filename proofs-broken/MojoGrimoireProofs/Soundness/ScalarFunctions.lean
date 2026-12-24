import MojoGrimoireProofs.Soundness.InitializerGrammarProof
import MojoGrimoireProofs.Soundness.ScalarParamState
import MojoGrimoireProofs.Soundness.RunMain
import MojoGrimoireProofs.Soundness.ScopedBody
import MojoGrimoireProofs.Soundness.ScalarBlockCheck
import MojoGrimoireProofs.Soundness.ScalarCleanup
import MojoGrimoireProofs.Soundness.ScalarEntry
import MojoGrimoireProofs.Soundness.Source

/-!
Soundness for programs of functions with `read` struct parameters and
list locals, and so for programs of scalar functions. Each accepted
program runs its `main`, found among any number of functions, on the
actual elaborator and interpreter at every fuel and available stack
depth. The functions take `Int` and `Bool` parameters by `read`, `var` or
`mut`, and structs by `read`, whose `Int` and `Bool` fields they may read,
and may declare `List[Int]` and `List[Bool]` locals, read their
elements, and change them: assign a whole list or one element, `append`
and `pop`. A body may call any of the functions, itself included, whatever
their names, with scalar arguments and with constructions of
`@fieldwise_init` structs or structs with eligible explicit initializers,
and the standard library's `len` of an `Int` or of a list local. The structs declare no destructor, and elaboration leaves
them as they are.

The body of every function, run from variables that bind its parameters
to cells, the caller's for a `mut` parameter, which two parameters share
only when both are `read`, is safe at some fuel when ordinary functions
and eligible initializers are safe at less fuel. Induction on fuel
establishes both guarantees together. The flow check of a function,
from the frame of its parameters, supplies the frame of its body and its final
locals to the interpreter's function-exit cleanup, and a `return` cleans
up the locals itself. The type phase's missing-return rule makes a body
that reaches its end belong to a function returning `None`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

variable {prog : Program}

/-- Every accepted program of the fragment, run as it is written, ends as a
sound program may, for every interpreter fuel and stack depth. -/
theorem runOpWritten (p : SourceProgram) (fragment : OpFunctions p.core)
    (structs : PlainStructs p.core) (accepted : checkProgram p.core = .ok ()) (fuel depth : Nat) :
    Allowed (runMain p.core fuel depth) := by
  obtain ⟨fd, found, mem⟩ := accepted_main structs accepted
  exact runMain_of_body found (accepted_main_params structs accepted found) (returned := fun _ _ => True)
    (fun n m _ => (opBodyRuns p fragment structs accepted mem n m []
      (accepted_main_params structs accepted found ▸ ParamCells.nil _ _)
      (opSafeCalls p fragment structs accepted n)).weaken fun _ _ _ => True.intro) fuel depth

/-- Every program of the fragment is sound for every interpreter fuel and
stack depth. -/
theorem runOpFunctions (p : SourceProgram) (fragment : OpFunctions p.core)
    (structs : PlainStructs p.core) (accepted : checkProgram p.core = .ok ()) (fuel depth : Nat) :
    Allowed (runMain (elaborateSource p).core fuel depth) := by
  change Allowed (runMain (elabProgram p.core) fuel depth)
  rw [elabProgram_struct_source p fragment]
  exact runOpWritten p fragment structs accepted fuel depth

/-- The fragment of scalar functions is an instance of the whole-language
source soundness statement. -/
theorem soundScalarFunctions : SoundOnSource ScalarFunctions :=
  fun p fragment accepted fuel => runOpFunctions p fragment.lists.ops accepted fuel _

end MojoGrimoire.Soundness
