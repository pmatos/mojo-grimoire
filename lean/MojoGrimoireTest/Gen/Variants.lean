import Lean.Elab.Command
import MojoGrimoireGen.Full.Program
import MojoGrimoireGen.Variants

/-!
The property tests of the variants of generated programs (#504): over
fixed seeds of the whole subset, every variant is defined and has its
program's outcome, and every kind of variant is made at least once.
-/

namespace MojoGrimoireTest.Gen.Variants

open MojoGrimoire.Core MojoGrimoireGen

/-- The seeds that every build checks. -/
def seeds : List Nat := List.range 40

/-- The variants of the programs of `seeds`, each with its seed, its
kind, whether it is defined with its program's outcome, and its text. -/
def checked : List (Nat × String × Bool × String) :=
  -- The seeds are checked side by side, since this is one of the longest tests.
  let checks := seeds.map fun seed => Task.spawn fun _ => match runG Full.genProgram seed with
    | none => []
    | some p => (Variants.variants p).map fun (kind, v) =>
      (seed, kind, (defined v).isSome && defined v == defined p, v.print)
  checks.flatMap Task.get

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let wrong := checked.filter (!·.2.2.1)
  unless wrong.isEmpty do
    throwError m!"{wrong.length} variants are not equivalent to their program:\n" ++
      "\n".intercalate (wrong.map fun (seed, kind, _, text) => s!"seed {seed}, {kind}:\n{text}")
  let missing := ["drop", "swap", "temp", "inline"].filter fun k => !checked.any (·.2.1 == k)
  unless missing.isEmpty do
    throwError m!"no variant of the kinds {missing}"

end MojoGrimoireTest.Gen.Variants
