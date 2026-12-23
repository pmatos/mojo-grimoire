import MojoGrimoire.Driver.Files
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
The command-line driver: `mojo-grimoire FILE.mojo [--fuel N]` parses,
checks, elaborates and runs a `.mojo` file, as the compiler's `mojo run`
does. `mojo-grimoire --print FILE.mojo` parses the file and prints the
program back as Mojo source (`MojoGrimoire.Print`), which shows how the
model reads it, with the exit code 0, or 3 on a syntax error.

The lines the program prints go to standard output. How the run ends is
the exit code, with a line on standard error that names the class of the
error, which the conformance suite compares with the compiler's:

- 0: the program finished;
- 1: the checker rejected it, `rejected: CLASS in DECL`;
- 2: it failed at run time, `run-time error: NAME`;
- 3: it has a syntax error, `syntax error: line N: MESSAGE`, or is
  outside the subset that the model covers, `outside the subset: line N:
  MESSAGE`, at the line where the statement that holds the construct starts
  (`MojoGrimoire.Parse.Subset`). A limit found only during execution
  has no source line and retains any output already printed.
- 4: the command line or the file could not be used.

The file may import others (#1817), which the driver finds from the root of
its program (`MojoGrimoire.Driver.loadFiles`). A line is then written
`FILE:N`, and an error of an import has the class `invalidImport`.

The executable's entry point, the top-level `main`, is the module
`MojoGrimoireCli`, which only calls `MojoGrimoire.Driver.main`. It is
outside this library, whose modules the spec document imports, since the
spec is an executable with a `main` of its own.
-/

namespace MojoGrimoire.Driver

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The name of a class of error, as the driver reports it. -/
def CheckError.className : CheckError → String
  | .unknownVariable .. => "unknownVariable"
  | .unknownStruct .. => "unknownStruct"
  | .unknownAttribute .. => "unknownAttribute"
  | .duplicate .. => "duplicate"
  | .invalidType .. => "invalidType"
  | .valueAsType .. => "valueAsType"
  | .recursiveStruct .. => "recursiveStruct"
  | .uncopyableField .. => "uncopyableField"
  | .traitConformance .. => "traitConformance"
  | .typeMismatch .. => "typeMismatch"
  | .notAList .. => "notAList"
  | .negativeIndex .. => "negativeIndex"
  | .constantIndexOutOfBounds .. => "constantIndexOutOfBounds"
  | .notPrintable .. => "notPrintable"
  | .arityMismatch .. => "arityMismatch"
  | .noMatchingInit .. => "noMatchingInit"
  | .noMatchingMethod .. => "noMatchingMethod"
  | .ambiguousCall .. => "ambiguousCall"
  | .ambiguousStringLength => "ambiguousStringLength"
  | .ambiguousStringIndex => "ambiguousStringIndex"
  | .ambiguousStringSlice => "ambiguousStringSlice"
  | .missingMethod .. => "missingMethod"
  | .violatedConstraint .. => "violatedConstraint"
  | .invalidConvention .. => "invalidConvention"
  | .invalidSelf .. => "invalidSelf"
  | .notAMethod .. => "notAMethod"
  | .noInitializer .. => "noInitializer"
  | .uninitializedUse .. => "uninitializedUse"
  | .implicitCopy .. => "implicitCopy"
  | .notCopyable .. => "notCopyable"
  | .transferFromBorrowed .. => "transferFromBorrowed"
  | .transferFromElement .. => "transferFromElement"
  | .immutablePlace .. => "immutablePlace"
  | .notAPlace .. => "notAPlace"
  | .argumentExclusivity .. => "argumentExclusivity"
  | .uninitializedAtExit .. => "uninitializedAtExit"
  | .partiallyDestroyed .. => "partiallyDestroyed"
  | .missingReturn .. => "missingReturn"
  | .invalidReturn .. => "invalidReturn"
  | .noMain => "noMain"
  | .notAReference => "notAReference"
  | .invalidOrigin .. => "invalidOrigin"
  | .escapingReference .. => "escapingReference"
  | .invalidatedReference .. => "invalidatedReference"
  | .notInLoop .. => "notInLoop"
  | .unsupportedBoundMethod .. => "unsupportedBoundMethod"
  | .raisingCall => "raisingCall"
  | .notMovable .. => "notMovable"
  | .missingExplicitDestruction .. => "missingExplicitDestruction"
  | .unexpectedKeyword .. => "unexpectedKeyword"
  | .invalidPattern _ => "invalidPattern"
  | .invalidCase .. => "invalidCase"
  | .caseWithoutType => "caseWithoutType"
  | .guardFallsThrough => "guardFallsThrough"
  | .unprovenConstraint .. => "unprovenConstraint"
  | .notMaterializable .. => "notMaterializable"
  | .failedEvaluation => "failedEvaluation"
  | .transferFromConstant .. => "transferFromConstant"
  | .invalidParameter .. => "invalidParameter"

/-- The name of a run-time error, as the driver reports it. -/
def RunError.name : RunError → String
  | .outOfFuel => "outOfFuel"
  | .indexOutOfBounds => "indexOutOfBounds"
  | .negativePower => "negativePower"
  | .raised msg => s!"raised ({msg})"
  | .stuck what => s!"stuck ({what})"

/-- The fuel of a run unless the command line gives another. -/
def defaultFuel : Nat := 100000000

/-- What the command line asks for: to run a file with some fuel, or to
print it back. -/
inductive Command where
  | run (file : String) (fuel : Nat)
  | print (file : String)

/-- The command that the command-line arguments give. -/
def parseArgs : List String → Option Command
  | [file] => some (.run file defaultFuel)
  | [file, "--fuel", n] => n.toNat?.map (.run file ·)
  | ["--print", file] => some (.print file)
  | _ => none

/-- The file that a command reads. -/
def Command.file : Command → String
  | .run file _ | .print file => file

/-- Prints the program of the text `source` back as Mojo source, as the
parser reads it before inference, and gives the exit code. -/
def printBack (source : String) : IO UInt32 := do
  match MojoGrimoire.Parse.parseRaw source with
  | .error e =>
    IO.eprintln s!"syntax error: line {e.line}: {e.message}"
    pure 3
  | .ok prog =>
    IO.print prog.print
    pure 0

/-- Writes a syntax error at `place`, and gives the exit code. -/
def reportSyntax (place message : String) : IO UInt32 := do
  IO.eprintln s!"syntax error: {place}: {message}"
  pure 3

/-- Writes a construct outside the subset at `place`, and gives the exit
code. -/
def reportOutside (place message : String) : IO UInt32 := do
  IO.eprintln s!"outside the subset: {place}: {message}"
  pure 3

/-- Writes the rejection `r`, whose declaration may have a file's number after
`mark`, and gives the exit code. -/
def reportRejected (mark : String) (r : Rejection) : IO UInt32 := do
  IO.eprintln s!"rejected: {CheckError.className r.error} in {writtenName mark (baseName r.decl)}"
  pure 1

/-- Runs the program `prog`, with `fuel`, and gives the exit code. `linked`
gives the exit code of an error of the checker that stands for one of
another kind (`reportLinkError`). -/
def runProgram (prog : Program) (fuel : Nat) (linked : CheckError → Option (IO UInt32) := fun _ => none) :
    IO UInt32 := do
  match runText prog fuel with
  | .rejected r =>
    if let some report := linked r.error then return ← report
    reportRejected prog.mark r
  | .finished out =>
    out.forM IO.print
    pure 0
  | .outside what out =>
    out.forM IO.print
    IO.eprintln s!"outside the subset: {what}"
    pure 3
  | .failed e out =>
    out.forM IO.print
    IO.eprintln s!"run-time error: {RunError.name e}"
    pure 2

/-- Writes the error `e` of a program of several files, and gives the exit
code. -/
def reportLinkError (e : MojoGrimoire.Parse.LinkError) : IO UInt32 := do
  let place := s!"{MojoGrimoire.Parse.showFile e.file}:{e.line}"
  let rejected (name : String) : IO UInt32 := do
    IO.eprintln s!"{place}: {e.message}"
    IO.eprintln s!"rejected: {name} in {place}"
    pure 1
  match e.kind with
  | .invalidImport | .moduleValue => rejected "invalidImport"
  | .duplicate => rejected "duplicate"
  | .moduleCall => rejected "missingMethod"
  | .recursive => rejected "recursiveStruct"
  | .syntax => reportSyntax place e.message
  | .outside => reportOutside place e.message

/-- The name that an error of the checker says is unknown, if it does. -/
def unknownName : CheckError → Option Name
  | .unknownVariable x | .unknownStruct x | .traitConformance _ x => some x
  | _ => none

/-- Runs the program of the main file `file`, with the text `source` and the
files that it imports. -/
def runFiles (file source : String) (fuel : Nat) : IO UInt32 := do
  match MojoGrimoire.Parse.joinFiles (← loadFiles file source) with
  | .error e => reportLinkError e
  | .ok joined =>
    let place (line : Nat) : String :=
      let (file, line) := joined.place line
      s!"{MojoGrimoire.Parse.showFile file}:{line}"
    let linked (e : CheckError) : Option (IO UInt32) :=
      ((unknownName e).bind joined.errorOf).map reportLinkError
    match joined.parse with
    | .error (.syntax e) => reportSyntax (place e.line) e.message
    | .error (.outside o) => reportOutside (place o.line) o.message
    | .error (.rejected r) =>
      if let some report := linked r.error then return ← report
      reportRejected joined.mark r
    | .ok prog => runProgram prog fuel linked

/-- Runs the driver on the command-line arguments `args`, and gives the
exit code. -/
def main (args : List String) : IO UInt32 := do
  let some cmd := parseArgs args
    | IO.eprintln "usage: mojo-grimoire FILE.mojo [--fuel N] | mojo-grimoire --print FILE.mojo"; pure 4
  let file := cmd.file
  let source ← try IO.FS.readFile file catch e => do
    IO.eprintln s!"cannot read {file}: {e}"
    return 4
  let fuel ← match cmd with
    | .print _ => return (← printBack source)
    | .run _ fuel => pure fuel
  if importsFiles source then return ← runFiles file source fuel
  match MojoGrimoire.Parse.parseSubset source with
  | .error (.syntax e) => reportSyntax s!"line {e.line}" e.message
  | .error (.outside o) => reportOutside s!"line {o.line}" o.message
  | .error (.rejected r) => reportRejected "" r
  | .ok prog => runProgram prog fuel

end MojoGrimoire.Driver
