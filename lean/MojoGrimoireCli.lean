import MojoGrimoire.Driver.Main
import MojoGrimoireGen.Cli

/-!
The root of the executable `mojo-grimoire`: the top-level `main`, which calls
the driver, `MojoGrimoire.Driver.main`, or, for `generate` and `shrink`, the
generator's command, `MojoGrimoireGen.Cli.main`, which needs Plausible and
so stays outside the model. It is a library of its own, outside
`MojoGrimoire`, because the spec document imports `MojoGrimoire` and is an
executable with a `main` of its own, which this one would clash with.
`MojoGrimoireTest` imports it, so the axiom check covers it.
-/

/-- The executable's entry point: the generator's command,
`MojoGrimoireGen.Cli.main`, for the commands `generate` and `shrink`, and
the driver, `MojoGrimoire.Driver.main`, otherwise. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "generate" :: _ | "shrink" :: _ => MojoGrimoireGen.Cli.main args
  | _ => MojoGrimoire.Driver.main args
