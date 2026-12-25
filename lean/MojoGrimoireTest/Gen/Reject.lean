import Lean.Elab.Command
import MojoGrimoireGen.Full.Program
import MojoGrimoireGen.RejectCases
import MojoGrimoire.Print.Source
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Driver.Main

/-!
The property tests of the rejected programs (#503): every mutation of the
programs of fixed seeds of the whole subset reads back from its printed
text and is rejected with the class it is for, and every class of
`tests/conformance/diagnostics.json` has a mutation. A build does not see
that this file changed, so `scripts/test_conformance_patterns.py` compares
the classes too.
-/

namespace MojoGrimoireTest.Gen.Reject

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Driver MojoGrimoireGen

/-- The seeds that every build checks. -/
def seeds : List Nat := List.range 40

/-- The mutations of the program of `seed` that break a property, each
with what goes wrong. -/
def problems (seed : Nat) : List String :=
  match runG Full.genProgram seed with
  | none => ["the generator failed"]
  | some p => Reject.allMutations.filterMap fun (cls, mutate) =>
    let q := mutate p
    let got := (Reject.rejectionWithCases? q).elim "nothing" fun r => CheckError.className r.error
    if !q.roundTrips then some s!"{cls}: the printer's round trip fails"
    else if got != cls then some s!"{cls}: rejected with {got}\n{q.print}"
    else none

open Lean Elab Command in
#eval show CommandElabM Unit from do
  -- The seeds are checked side by side, since this is one of the longest tests.
  let checks := seeds.map fun seed => Task.spawn fun _ => (problems seed).map (s!"seed {seed}: " ++ ·)
  let failures := checks.flatMap Task.get
  unless failures.isEmpty do
    throwError m!"{failures.length} mutations are not rejected with their class:\n" ++
      "\n".intercalate failures

-- Every mutation is for a different class.
#guard (Reject.allMutations.map (·.1)).eraseDups.length == Reject.allMutations.length

/-- The classes that the patterns of `file` name, such as those of
`tests/conformance/diagnostics.json`. -/
def patternClasses (file : System.FilePath) : IO (Array String) := do
  let data ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let patterns ← IO.ofExcept (data.getObjVal? "patterns" >>= (·.getArr?))
  patterns.mapM fun pattern => IO.ofExcept (pattern.getObjValAs? String "class")

-- The mutations are for the classes of the patterns, no more and no fewer.
-- Their number is not written here: two pull requests that each add a class
-- would both change it.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let some folder := (System.FilePath.mk (← getFileName)).parent | throwError "this file has no folder"
  let suite := folder / ".." / ".." / ".." / "tests" / "conformance"
  let files := (← suite.readDir).filter fun file =>
    file.fileName.startsWith "diagnostics" && file.fileName.endsWith ".json"
  let classes := (← files.flatMapM (patternClasses ·.path)).toList.eraseDups
  let mutated := Reject.allMutations.map (·.1)
  let missing := classes.filter (!mutated.contains ·)
  let extra := mutated.filter (!classes.contains ·)
  unless missing.isEmpty && extra.isEmpty do
    throwError m!"classes of the patterns with no mutation: {missing}; mutations for no pattern: {extra}"

end MojoGrimoireTest.Gen.Reject
