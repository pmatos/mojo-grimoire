import MojoGrimoire.Parse.FirstError
import MojoGrimoire.Driver.Files
import MojoGrimoire.Driver.Surroundings
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
The command-line driver: `mojo-grimoire FILE.mojo [--fuel N]` parses,
checks, elaborates and runs a `.mojo` file, as the compiler's `mojo run`
does. The program finds only the files, input, variables and arguments that
the command line gives it (`MojoGrimoire.Driver.Surroundings`).
`mojo-grimoire --print FILE.mojo` parses the file and prints the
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
  | .unhandledError => "unhandledError"
  | .noCommonError => "noCommonError"
  | .notMovable .. => "notMovable"
  | .missingExplicitDestruction .. => "missingExplicitDestruction"
  | .unexpectedKeyword .. => "unexpectedKeyword"
  | .invalidPattern _ => "invalidPattern"
  | .invalidCase .. => "invalidCase"
  | .caseWithoutType => "caseWithoutType"
  | .guardFallsThrough => "guardFallsThrough"
  | .conflictingSignature .. => "conflictingSignature"
  | .badUnpack => "badUnpack"
  | .consumingManager .. => "consumingManager"
  | .unprovenConstraint .. => "unprovenConstraint"
  | .notMaterializable .. => "notMaterializable"
  | .failedEvaluation => "failedEvaluation"
  | .transferFromConstant .. => "transferFromConstant"
  | .typeAsValue .. => "typeAsValue"
  | .invalidParameter .. => "invalidParameter"
  | .invalidDecorator .. => "invalidDecorator"
  | .inlinedRecursion .. => "inlinedRecursion"
  | .unavailableFunction .. => "unavailableFunction"
  | .invalidCapture .. => "invalidCapture"
  | .notCaptured .. => "notCaptured"
  | .settled _ e => CheckError.className e

/-- The name of a run-time error, as the driver reports it. -/
def RunError.name : RunError → String
  | .outOfFuel => "outOfFuel"
  | .indexOutOfBounds => "indexOutOfBounds"
  | .negativePower => "negativePower"
  | .dataRace what => s!"dataRace ({what})"
  | .noValueAt n what => s!"noValueAt (address {n}: {what})"
  | .raised msg => s!"raised ({msg})"
  | .exited code => s!"exit ({code % 256})"
  | .stuck what => s!"stuck ({what})"

/-- The fuel of a run unless the command line gives another. -/
def defaultFuel : Nat := 100000000

/-- How to run a program: its fuel, and what it finds around it. -/
structure RunOptions where
  fuel : Nat := defaultFuel
  around : Surroundings := {}
  /-- How many times the orders that are all tried may depart from the order in
  turn, if they are. -/
  orders : Option Nat := none

/-- What the command line asks for: to run a file, or to print it back. -/
inductive Command where
  | run (file : String) (options : RunOptions)
  | print (file : String)

/-- The command that runs the file `file`, if it is known yet, or the one that
the arguments name, with `options` and those that the arguments add. -/
def parseRun (file : Option String) (options : RunOptions) : List String → Option Command
  | [] => file.map (.run · options)
  | "--" :: arguments => file.map (.run · { options with around.arguments := arguments })
  | "--stdin" :: rest => parseRun file { options with around.stdin := true } rest
  | "--fuel" :: n :: rest => do parseRun file { options with fuel := ← n.toNat? } rest
  | "--order" :: n :: rest => do parseRun file { options with around.order := .seeded (← n.toNat?) } rest
  | "--orders" :: n :: rest => do parseRun file { options with orders := some (← n.toNat?) } rest
  | "--races" :: rest => parseRun file { options with around.onRace := .note } rest
  | "--root" :: dir :: rest => parseRun file { options with around.root := some dir } rest
  | "--env" :: v :: rest => do
    let environment := options.around.environment ++ [← variableOf v]
    parseRun file { options with around.environment := environment } rest
  | x :: rest => if file.isSome || x.startsWith "--" then none else parseRun (some x) options rest

/-- The command that the command-line arguments give. -/
def parseArgs : List String → Option Command
  | ["--print", file] => some (.print file)
  | args => parseRun none {} args

/-- How the command line is written. -/
def usage : String :=
  "usage: mojo-grimoire FILE.mojo [--fuel N] [--root DIR] [--stdin] [--env NAME=TEXT]... " ++
  "[--order N | --orders N] [--races] [-- ARG...]\n" ++
  "       mojo-grimoire --print FILE.mojo"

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

/-- The most orders that `runOrders` tries. -/
def mostOrders : Nat := 20000

/-- Runs the program `prog` of the file `file` once for each order of the turns
of its threads that departs from the order in turn at most `most` times
(`everyOrder`), and writes each way in which it ended, with how many of the
orders end so and one of them, as the turns at which it passes over threads
(#2069). -/
def runOrders (file : String) (prog : Program) (options : RunOptions) (most : Nat) : IO UInt32 := do
  let before ← options.around.load file
  let run (skips : List (Nat × Nat)) : Outcome × List Nat :=
    let (outcome, after) := runIn prog { before with order := .departing skips [] } options.fuel (parts := printedText)
    (outcome, match after.order with
      | .departing _ ready => ready
      | _ => [])
  let (found, all) := everyOrder run most mostOrders [[]] #[]
  let mut ends : Array (Outcome × List (Nat × Nat) × Nat) := #[]
  for (skips, outcome) in found do
    match ends.findIdx? (·.1 == outcome) with
    | some i => ends := ends.modify i fun (o, first, n) => (o, first, n + 1)
    | none => ends := ends.push (outcome, skips, 1)
  for (outcome, skips, n) in ends do
    IO.println s!"## {n} of {found.size} orders, such as {skips}"
    match outcome with
    | .rejected r => return ← reportRejected prog.mark r
    | .finished out => out.forM IO.print
    | .outside what out => out.forM IO.print; IO.println s!"outside the subset: {what}"
    | .failed e out => out.forM IO.print; IO.println s!"run-time error: {RunError.name e}"
  if !all then IO.println s!"## there are more than {mostOrders} orders"
  pure 0

/-- Runs the program `prog` of the file `file`, as `options` says, and gives
the exit code. `linked` gives the exit code of an error of the checker that
stands for one of another kind (`reportLinkError`). -/
def runProgram (file : String) (prog : Program) (options : RunOptions)
    (linked : CheckError → Option (IO UInt32) := fun _ => none) : IO UInt32 := do
  if let some most := options.orders then return ← runOrders file prog options most
  let before ← options.around.load file
  let (outcome, after) := runIn prog before options.fuel (parts := printedText)
  options.around.save before after
  match outcome with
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
  | .invalidImport => rejected "invalidImport"
  | .duplicate => rejected "duplicate"
  | .unknownName => rejected "unknownVariable"
  | .moduleCall => rejected "missingMethod"
  | .recursive => rejected "recursiveStruct"
  | .raisingCall => rejected "raisingCall"
  | .invalidDecorator => rejected "invalidDecorator"
  | .conformance => rejected "traitConformance"
  | .valueAsType => rejected "valueAsType"
  | .syntax => reportSyntax place e.message
  | .outside => reportOutside place e.message

/-- The name that an error of the checker says is unknown, if it does. -/
def unknownName : CheckError → Option Name
  | .unknownVariable x | .unknownStruct x | .traitConformance _ x => some x
  | _ => none

/-- Runs the program of the main file `file`, with the text `source` and the
files that it imports. -/
def runFiles (file source : String) (options : RunOptions) : IO UInt32 := do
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
    | .ok prog => runProgram file prog options linked

/-- Runs the driver on the command-line arguments `args`, and gives the
exit code. -/
def main (args : List String) : IO UInt32 := do
  let some cmd := parseArgs args
    | IO.eprintln usage; pure 4
  let file := cmd.file
  let source ← try IO.FS.readFile file catch e => do
    IO.eprintln s!"cannot read {file}: {e}"
    return 4
  let options ← match cmd with
    | .print _ => return (← printBack source)
    | .run _ options => pure options
  if importsFiles source then return ← runFiles file source options
  let stem := (file : System.FilePath).fileStem
  let read := match MojoGrimoire.Parse.shownTokens? (stem.getD "") source with
    | some toks => MojoGrimoire.Parse.readTokens "" stem.toList toks
    | none => MojoGrimoire.Parse.readProgram source stem
  match read with
  | .error (.syntax e) => reportSyntax s!"line {e.line}" e.message
  | .error (.outside o) => reportOutside s!"line {o.line}" o.message
  | .error (.rejected r) => reportRejected "" r
  | .ok prog => runProgram file prog options

end MojoGrimoire.Driver
