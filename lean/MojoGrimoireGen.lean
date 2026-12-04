import MojoGrimoireGen.Basic
import MojoGrimoireGen.Checksum
import MojoGrimoireGen.Scalar
import MojoGrimoireGen.Full.Program
import MojoGrimoireGen.Reject
import MojoGrimoireGen.Variants
import MojoGrimoireGen.Shrink
import MojoGrimoireGen.Cli

/-!
The generators of Mojo programs (#493): random programs written from the
model's syntax, which validation must accept and whose outcome execution
predicts, so that they test the model and the compiler. They are built on
Plausible (ADR-2026-11-15-1905) and live outside `MojoGrimoire`, so that
the model imports no dependency.
-/
