import Lean.Elab.Command
import MojoGrimoireGen.Scalar
import MojoGrimoire.Print.Source
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Soundness.Statement
import MojoGrimoireTest.Gen.Reference
import MojoGrimoireTest.Gen.Recheck

/-!
The property tests of the model on generated programs of the scalar
fragment (#294, #500), over fixed seeds, so that every build checks the
same programs and a failure names the seed that reproduces it. For each
generated program:

- the parser reads its printed text back as the same program;
- after inference it is in the scalar fragment, `scalarBlock`;
- it is accepted, `checkProgram`: a rejection is a bug in the generator or
  in validation;
- it is still accepted after elaboration: `checkElaborated` accepts what
  `checkSource` returns, the tested property of #38 (ADR-2026-12-07-0953);
- its run never gets stuck, and since its loops are bounded it finishes
  within a fixed fuel;
- what it prints is what the naive reference evaluator prints.
-/

namespace MojoGrimoireTest.Gen.Scalar

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Elab
  MojoGrimoire.Interp MojoGrimoire.Soundness MojoGrimoireGen

/-- The seeds that every build checks. -/
def seeds : List Nat := List.range 300

/-- The fuel of each run: far more than a program of bounded loops of the
default shape takes. -/
def fuel : Nat := 1000000

/-- Whether a program after inference is a `main` of the scalar fragment,
`ScalarMain` as a test. -/
def scalarMain (prog : Program) : Bool :=
  prog.structs.isEmpty && match prog.funs with
    | [fd] => fd.name == "main" && fd.params.isEmpty && fd.result == .noneType &&
      fd.origin.isNone && scalarBlock fd.body
    | _ => false

/-- The properties that the program generated from `seed` breaks. -/
def problems (seed : Nat) : List String :=
  match runG Scalar.genProgram seed with
  | none => ["the generator failed"]
  | some raw =>
    let prog := inferRaw raw
    let checks : List (Bool × String) := [
      (raw.roundTrips, "the printer's round trip fails"),
      (scalarMain prog, "it is not in the scalar fragment"),
      ((checkProgram prog).isOk, "it is rejected"),
      (rechecks prog, "it is accepted, but rejected after elaboration"),
      (match run prog fuel with
        | .failed (.stuck _) _ => false
        | _ => true, "its run gets stuck"),
      (match run prog fuel with
        | .finished out => Reference.runMain raw == some out
        | _ => false, "its run does not finish as the reference evaluator's")]
    checks.filterMap fun (ok, why) => if ok then none else some why

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let failures := seeds.filterMap fun seed =>
    match problems seed with
    | [] => none
    | ps =>
      let text := ((runG Scalar.genProgram seed).map (·.print)).getD ""
      some s!"seed {seed}: {", ".intercalate ps}\n{text}"
  unless failures.isEmpty do
    throwError m!"{failures.length} generated programs break a property:\n" ++
      "\n".intercalate failures

end MojoGrimoireTest.Gen.Scalar
