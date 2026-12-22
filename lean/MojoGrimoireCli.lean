import MojoGrimoire.Driver.Main
import MojoGrimoireGen.Cli
import MojoGrimoireSuite

/-!
The root of the executable `mojo-grimoire`: the top-level `main`, which calls
the driver, `MojoGrimoire.Driver.main`, or, for `generate`, `shrink` and
`statements`, the generator's command, `MojoGrimoireGen.Cli.main`, which needs Plausible and
so stays outside the model, or, for `check-suite`, the checks of the programs
of `tests/`, `MojoGrimoireSuite.main`. It is a library of its own, outside
`MojoGrimoire`, because the spec document is an executable with a `main` of
its own, which this one would clash with. The axiom check imports it, so it
checks it like every other module.
-/

/-- The executable's entry point: the generator's command,
`MojoGrimoireGen.Cli.main`, for the commands `generate`, `shrink` and
`statements`, the checks of the programs of `tests/`,
`MojoGrimoireSuite.main`, for `check-suite`, and the driver,
`MojoGrimoire.Driver.main`, otherwise. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "generate" :: _ | "shrink" :: _ | "statements" :: _ => MojoGrimoireGen.Cli.main args
  | "check-suite" :: rest => MojoGrimoireSuite.main rest
  | _ => MojoGrimoire.Driver.main args
