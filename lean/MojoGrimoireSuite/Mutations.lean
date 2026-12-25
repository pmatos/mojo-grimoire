import MojoGrimoireGen.Full.Program
import MojoGrimoireGen.RejectCases
import MojoGrimoire.Print.Source
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Driver.Main

/-!
The property test of the rejected programs (#503): every mutation of the
programs of fixed seeds of the whole subset reads back from its printed
text and is rejected with the class it is for. That every class has a
mutation is checked by `MojoGrimoireTest.Gen.Reject`.
-/

namespace MojoGrimoireSuite.Mutations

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

/-- Checks the mutations, and fails with each one that is not rejected with
its class. -/
def check : IO Unit := do
  let checks := seeds.map fun seed => Task.spawn fun _ => (problems seed).map (s!"seed {seed}: " ++ ·)
  let failures := checks.flatMap Task.get
  unless failures.isEmpty do
    throw (IO.userError (s!"{failures.length} mutations are not rejected with their class:\n" ++
      "\n".intercalate failures))

end MojoGrimoireSuite.Mutations
