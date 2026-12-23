import MojoGrimoire.Parse.Subset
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
  match MojoGrimoire.Parse.parseSubset source with
  | .error (.syntax e) =>
    IO.eprintln s!"syntax error: line {e.line}: {e.message}"
    pure 3
  | .error (.outside o) =>
    IO.eprintln s!"outside the subset: line {o.line}: {o.message}"
    pure 3
  | .ok prog =>
    match run prog fuel with
    | .rejected r =>
      IO.eprintln s!"rejected: {CheckError.className r.error} in {baseName r.decl}"
      pure 1
    | .finished out =>
      out.forM IO.println
      pure 0
    | .outside what out =>
      out.forM IO.println
      IO.eprintln s!"outside the subset: {what}"
      pure 3
    | .failed e out =>
      out.forM IO.println
      IO.eprintln s!"run-time error: {RunError.name e}"
      pure 2

end MojoGrimoire.Driver
