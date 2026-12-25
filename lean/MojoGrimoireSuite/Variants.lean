import MojoGrimoireGen.Full.Program
import MojoGrimoireGen.Variants

/-!
The check of the variants of generated programs (#504): over fixed seeds of
the whole subset, every variant is defined and has its program's outcome, and
every kind of variant is made at least once.

`mojo-grimoire check-suite` runs it, compiled. It was an `#eval` of a Lean test
until 2026-12-25: each program is run about a hundred times, which took
Lean's interpreter an hour in CI.
-/

namespace MojoGrimoireSuite.Variants

open MojoGrimoire.Core MojoGrimoireGen

/-- The seeds that every build checks. -/
def seeds : List Nat := List.range 40

/-- The variants of the programs of `seeds`, each with its seed, its
kind, whether it is defined with its program's outcome, and its text. -/
def checked (_ : Unit) : List (Nat × String × Bool × String) :=
  -- The seeds are checked side by side, since this is one of the longest checks.
  let checks := seeds.map fun seed => Task.spawn fun _ => match runG Full.genProgram seed with
    | none => []
    | some p =>
      let expected := defined p
      (Variants.variants p).map fun (kind, v) =>
        let outcome := defined v
        (seed, kind, outcome.isSome && outcome == expected, v.print)
  checks.flatMap Task.get

/-- Checks the variants, and fails with each one that is not equivalent to its
program, or with each kind that no seed gives. -/
def check : IO Unit := do
  let checked := checked ()
  let wrong := checked.filter (!·.2.2.1)
  unless wrong.isEmpty do
    throw (IO.userError (s!"{wrong.length} variants are not equivalent to their program:\n" ++
      "\n".intercalate (wrong.map fun (seed, kind, _, text) => s!"seed {seed}, {kind}:\n{text}")))
  let missing := ["drop", "swap", "temp", "inline"].filter fun k => !checked.any (·.2.1 == k)
  unless missing.isEmpty do
    throw (IO.userError s!"no variant of the kinds {missing}")

end MojoGrimoireSuite.Variants
