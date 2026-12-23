import Lean.Elab.Command
import MojoGrimoireGen.Full.Program
import MojoGrimoireGen.Reject
import MojoGrimoire.Print.Source
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Parse.CaseErrors
import MojoGrimoire.Driver.Main

/-!
The property tests of the rejected programs (#503): every mutation of the
programs of fixed seeds of the whole subset reads back from its printed
text and is rejected with the class it is for. That every class of
`tests/conformance/diagnostics.json` has a mutation is checked by
`scripts/test_conformance.py`, which runs when the file changes.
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
  | some p => Reject.mutations.filterMap fun (cls, mutate) =>
    let q := mutate p
    let got := match (withCases q).bind (fun q => checkProgram (inferRaw q)) with
      | .ok _ => "nothing"
      | .error r => CheckError.className r.error
    if !q.roundTrips then some s!"{cls}: the printer's round trip fails"
    else if got != cls then some s!"{cls}: rejected with {got}\n{q.print}"
    else none

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let failures := seeds.flatMap fun seed => (problems seed).map (s!"seed {seed}: " ++ ·)
  unless failures.isEmpty do
    throwError m!"{failures.length} mutations are not rejected with their class:\n" ++
      "\n".intercalate failures

-- Every mutation is for a different class, and there are 49 of them, as
-- in `tests/conformance/diagnostics.json` and the files beside it.
#guard (Reject.mutations.map (·.1)).eraseDups.length == 49
#guard Reject.mutations.length == 49

end MojoGrimoireTest.Gen.Reject
