import MojoGrimoireTest.AxiomsGuard

/-!
The guard on what could take `#check_axioms` over (ADR-2026-11-15-1906,
#537). Lean tries a command's macros before its elaborators, and the parser
of higher priority wins, so a macro for the command, another elaborator for
it or another syntax that starts with its keyword could stop the check from
running. Each case below adds one in a scratch environment, logs what
`takeovers` says, and throws the environment away, so the check of `lean/`
never sees it. `#guard_msgs` fails the build when a verdict changes.

A takeover that stops the check from running is caught by
`scripts/build-lean.sh` instead, which requires the line that the check logs
when it passes.
-/

namespace MojoGrimoireTest.AxiomsTakeover

open Lean Elab Command MojoGrimoireTest MojoGrimoireTest.AxiomsGuard

/-- Runs `setup` in a scratch environment and logs what `takeovers` finds,
then restores the environment. -/
def findings (setup : CommandElabM Unit) : CommandElabM Unit :=
  withoutModifyingEnv do
    setup
    let found := takeovers (← getEnv) ``elabCheckAxioms
    logInfo (if found.isEmpty then "none" else "\n".intercalate found)

end MojoGrimoireTest.AxiomsTakeover

open MojoGrimoireTest.AxiomsGuard MojoGrimoireTest.AxiomsTakeover

/-- info: none -/
#guard_msgs in
run_cmd findings (pure ())

/-- info: dropCheck is a macro for #check_axioms -/
#guard_msgs in
run_cmd
  findings (elabSource
    ["@[macro MojoGrimoireTest.checkAxioms] def dropCheck : Lean.Macro := fun _ => `(section end)"])

/-- info: skipCheck elaborates #check_axioms -/
#guard_msgs in
run_cmd
  findings (elabSource
    ["@[command_elab MojoGrimoireTest.checkAxioms]
      def skipCheck : Lean.Elab.Command.CommandElab := fun _ => pure ()"])

/-- info: 2 syntaxes start with #check_axioms -/
#guard_msgs in
run_cmd
  findings (elabSource
    ["syntax (name := otherCheck) (priority := high) \"#check_axioms \" ident+ : command"])

-- A path is under a directory only when the directory's components start it.
#guard MojoGrimoireTest.isUnder "/a/b" "/a/b/c.olean"
#guard !MojoGrimoireTest.isUnder "/a/b" "/a/bc/d.olean"
#guard !MojoGrimoireTest.isUnder "/a/b/c" "/a/b"
