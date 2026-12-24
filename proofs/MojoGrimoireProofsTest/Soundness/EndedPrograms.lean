import Lean.Elab.Command
import MojoGrimoireGen.Scalar
import MojoGrimoire.Parse.Infer
import MojoGrimoireProofs.Soundness.Ended.Run
import MojoGrimoireProofsTest.Soundness.Fragments
import MojoGrimoireProofsTest.Soundness.ListPrograms
import MojoGrimoireProofsTest.Soundness.StructPrograms

/-!
The tested property that the elaboration of an accepted scalar program, or
of one with lists of numbers and truth values or with structs built field by
field or by an initializer, passes `Ended.program`, so that `elaborated_alike` holds of it. No
theorem says so: the elaborator's many ways to end a value make its proof
long. The programs are those that `MojoGrimoireGen.Scalar`, `ListPrograms`
and `StructPrograms` generate from fixed seeds, and
the programs of the conformance suite with a file of their own that are in
`ScalarFunctions` and accepted (`worthReading`). Each must also print the
same without its ends.
-/

namespace MojoGrimoireTest.Soundness.EndedPrograms

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp
  MojoGrimoire.Soundness MojoGrimoireGen MojoGrimoireTest.Soundness.Fragments

/-- The seeds that every build checks. -/
def seeds : List Nat := List.range 300

/-- The programs that `gen` makes from the seeds below `n` and the checker accepts, each with the name of its `kind`. -/
def accepted (kind : String) (gen : G Program) (n : Nat) : List (String × Program) :=
  (List.range n).filterMap fun seed => (runG gen seed).bind fun raw =>
    let prog := inferRaw raw
    if (checkProgram prog).isOk then some (s!"{kind} seed {seed}", prog) else none

/-- What the elaboration of the accepted program `prog` breaks. A run that
takes more fuel than this is not compared. -/
def problems (prog : Program) : List String :=
  let explicit := elabProgram prog
  let ends := runMain explicit 20000
  [(Ended.program explicit, "an end meets no value, or a read follows an end"),
    (ends matches .failed .outOfFuel _ || ends == runMain prog 20000, "it runs otherwise without its ends")].filterMap
      fun (ok, why) => if ok then none else some why

/-- Whether the test reads the program of the text `text`: not when it
names a type of list or a member of `self`. Few programs that do are
scalar, only by what they declare and never use, and parsing and checking
them would take most of the time. -/
def worthReading (text : String) : Bool :=
  !text.contains "List[" && !text.contains "self."

/-- The suite's programs with a file of their own that are in
`ScalarFunctions` and accepted, with their files. -/
def suitePrograms : IO (Array (String × Program)) := do
  let files := (← System.FilePath.walkDir "../tests/conformance").filter (·.extension == some "mojo")
  let texts ← files.mapM fun file => do pure (file.toString, ← IO.FS.readFile file)
  return (texts.filter (worthReading ·.2)).filterMap fun (file, text) =>
    match parse text with
    | .ok prog => if decide (ScalarFunctions prog) && (checkProgram prog).isOk then some (file, prog) else none
    | .error _ => none

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let generated := seeds.filterMap fun seed => (runG Scalar.genProgram seed).map fun raw => (s!"seed {seed}", inferRaw raw)
  let suite ← suitePrograms
  unless generated.length == seeds.length do throwError "the generator failed"
  -- A test that reads no program passes for nothing.
  unless suite.size ≥ 80 do throwError m!"only {suite.size} scalar programs were found in the suite"
  let lists := accepted "list" ListPrograms.genProgram 200
  unless lists.length ≥ 120 && lists.all fun (_, prog) => decide (ListFunctions.v2 prog) do
    throwError m!"{lists.length} programs with lists are accepted, or one of them is not in `ListFunctions`"
  let structs := accepted "struct" StructPrograms.genProgram 100
  unless structs.length ≥ 90 && structs.all fun (_, prog) => decide (StructFunctions prog) do
    throwError m!"{structs.length} programs with structs are accepted, or one of them is not in `StructFunctions`"
  let failures := (generated ++ lists ++ structs ++ suite.toList).filterMap fun (name, prog) =>
    match problems prog with
    | [] => none
    | ps => some s!"{name}: {", ".intercalate ps}"
  unless failures.isEmpty do
    throwError m!"{failures.length} programs break the property:\n" ++ "\n".intercalate failures

end MojoGrimoireTest.Soundness.EndedPrograms
