import Lean.Elab.Command
import MojoGrimoire.Print.Source
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Driver.Main

/-!
The checks that read the programs of `tests/` from the disk:

- The printer's round trip (#499). Every `.mojo` file under
  `tests/conformance` and `tests/sweep` that the parser reads must print as
  text that the parser reads back as the same program, and hold no
  construct that only elaboration inserts.
- The elaboration recheck (#38). Every file that the subset's parser reads
  as a source program that `checkSource` accepts must have an elaboration
  that `checkElaborated` accepts too. The human ruled on 2026-12-07 that
  this property is tested, here and on generated programs
  (`MojoGrimoireTest.Gen.Full` and `MojoGrimoireTest.Gen.Scalar`), and not
  proved (ADR-2026-12-07-0953).

It is a library of its own, which needs the input directory
`suitePrograms`: Lake traces the text of those files, so that adding or
changing one reruns this check, and only this check.
-/

namespace MojoGrimoireSuite

open MojoGrimoire.Core MojoGrimoire.Parse

/-- The `.mojo` files under `dir`, sorted. -/
def mojoFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let files ← dir.walkDir
  pure ((files.filter (·.extension == some "mojo")).qsort (·.toString < ·.toString))

/-- Why the program of the text `source` does not come back from its
printed text, if it does not. A text that the parser does not read is
skipped. -/
def roundTripProblem (source : String) : Option String :=
  match parseRaw source with
  | .error _ => none
  | .ok prog =>
    if !prog.printable then some "holds a construct that only elaboration inserts"
    else match parseRaw prog.print with
      | .error e => some s!"its printed text has a syntax error at line {e.line}: {e.message}"
      | .ok prog' =>
        if prog'.canonicalDeinitDecls == prog.canonicalDeinitDecls then none
        else some "its printed text reads as another program"

/-- The fewest files that the check must find, so that a wrong path cannot
pass it by finding none. -/
def minimumFiles : Nat := 1000

/-- Checks the round trip on every `.mojo` file under `tests/`, the
directory beside this package, and fails with each file that breaks it. -/
def checkRoundTrips (tests : System.FilePath) : IO Unit := do
  let files ← mojoFiles tests
  if files.size < minimumFiles then
    throw (IO.userError s!"found {files.size} .mojo files under {tests}, fewer than {minimumFiles}")
  let mut problems : Array String := #[]
  for file in files do
    if let some why := roundTripProblem (← IO.FS.readFile file) then
      problems := problems.push s!"{file}: {why}"
  unless problems.isEmpty do
    throw (IO.userError (s!"the printer's round trip fails on {problems.size} programs:\n" ++
      "\n".intercalate problems.toList))

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let here : System.FilePath := ⟨← getFileName⟩
  let lean := here.parent.getD "."
  checkRoundTrips (lean / ".." / "tests")

open MojoGrimoire.Check MojoGrimoire.Elab

/-- How the program of the text `source` relates to the elaboration
recheck: `none` when the text is not in the subset or its source is not
accepted, `some true` when it is accepted and its elaboration rechecks,
and `some false` with the reason otherwise. A program that the subset's
parser reads is always a source program, so one outside the source grammar
fails too. -/
def recheck (source : String) : Option (Bool × String) :=
  match parseSubset source with
  | .error _ => none
  | .ok prog => match SourceProgram.ofCore? prog with
    | none => some (false, "parsed as a program outside the source grammar")
    | some src => match checkSource src with
      | .error _ => none
      | .ok ir => match checkElaborated ir with
        | .ok () => some (true, "")
        | .error r => some (false, s!"{MojoGrimoire.Driver.CheckError.className r.error} in {r.decl}")

/-- The fewest accepted programs that the recheck must see, so that a
change to the parser or the checker cannot pass it by accepting none. -/
def minimumAccepted : Nat := 450

/-- Checks that every accepted source program under `tests/` is still
accepted after its elaboration, and fails with each file that is not. -/
def checkRechecks (tests : System.FilePath) : IO Unit := do
  let files ← mojoFiles tests
  let mut accepted := 0
  let mut problems : Array String := #[]
  for file in files do
    match recheck (← IO.FS.readFile file) with
    | none => pure ()
    | some (true, _) => accepted := accepted + 1
    | some (false, why) =>
      accepted := accepted + 1
      problems := problems.push s!"{file}: {why}"
  if accepted < minimumAccepted then
    throw (IO.userError s!"the elaboration recheck saw {accepted} accepted programs under {tests}, \
      fewer than {minimumAccepted}")
  unless problems.isEmpty do
    throw (IO.userError (s!"{problems.size} accepted programs are rejected after elaboration:\n" ++
      "\n".intercalate problems.toList))

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let here : System.FilePath := ⟨← getFileName⟩
  let lean := here.parent.getD "."
  checkRechecks (lean / ".." / "tests")

end MojoGrimoireSuite
