import Lean.Elab.Command
import MojoGrimoireGen.RejectCases

/-!
Every class of `tests/conformance/diagnostics.json` has a mutation of the
generated programs (#503). A build does not see that this file changed, so
`scripts/test_conformance_patterns.py` compares the classes too. That each
mutation is rejected with its class is checked by
`MojoGrimoireSuite.Mutations`.
-/

namespace MojoGrimoireTest.Gen.Reject

open MojoGrimoireGen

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
