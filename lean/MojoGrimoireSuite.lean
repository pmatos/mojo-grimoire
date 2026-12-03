import Lean.Elab.Command
import MojoGrimoire.Print.Source

/-!
The checks that read the programs of `tests/` from the disk: the printer's
round trip (#499). Every `.mojo` file under `tests/conformance` and
`tests/sweep` that the parser reads must print as text that the parser
reads back as the same program, and hold no construct that only
elaboration inserts.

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
      | .ok prog' => if prog' == prog then none else some "its printed text reads as another program"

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

end MojoGrimoireSuite
