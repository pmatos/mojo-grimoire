import MojoGrimoireSuite.CopyMethods
import MojoGrimoireSuite.Generated
import MojoGrimoireSuite.Json
import MojoGrimoireSuite.Mutations
import MojoGrimoireSuite.Shrinking
import MojoGrimoireSuite.Variants
import MojoGrimoire.Print.Source
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Driver.Main

/-!
The checks that read the programs of `tests/` from the disk:

- The printer's round trip (#499). Every program under
  `tests/` that the parser reads must print as
  text that the parser reads back as the same program, and hold no
  construct that only elaboration inserts.
- The elaboration recheck (#38). Every program that the subset's parser reads
  as a source program that `checkSource` accepts must have an elaboration
  that `checkElaborated` accepts too. The human ruled on 2026-12-07 that
  this property is tested, here and on generated programs
  (`MojoGrimoireSuite.Generated` and `MojoGrimoireTest.Gen.Scalar`), and not
  proved (ADR-2026-12-07-0953).

Both read the programs that share their setup too, assembled from the
`.cases.json` files as `scripts/conformance_cases.py` does (#1427). The round
trip reads the setup of such a file once, with the statements of all its
programs. The recheck leaves out those that `tests/conformance` records as
rejected, which have no elaboration.

`mojo-grimoire check-suite TESTS` runs both, and the checks of generated programs
that take Lean's interpreter long, compiled and on every core, and
the default target `suiteChecks` of the package runs that command, so every
build does. Lake traces the text of the programs there, so that adding or
changing one reruns the command and compiles nothing. The first two were `#eval`s of
this module until 2026-12-22: Lean's interpreter took over ten minutes on
the 30,000 programs, on one core, after every change to one of them.
-/

namespace MojoGrimoireSuite

open MojoGrimoire.Core MojoGrimoire.Parse

/-- The `.mojo` files under `dir`, sorted. -/
def mojoFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let files ← dir.walkDir
  pure ((files.filter (·.extension == some "mojo")).qsort (·.toString < ·.toString))

/-- The lines of the program that the lines `template` give for the
statements: those between `#each` and `#end`, gathered in `block`, once for
each statement, with its number for `$n` and its lines, indented as that
line is, for a line `$body`. -/
def assemble (statements : Array String) (block : Option (Array String)) :
    List String → Array String
  | [] => #[]
  | "#each" :: rest => assemble statements (some #[]) rest
  | line :: rest => match block with
    | none => #[line] ++ assemble statements none rest
    | some inner =>
      if line != "#end" then assemble statements (some (inner.push line)) rest
      else (statements.mapIdx fun n s => inner.flatMap fun l =>
          if l.trimAscii != "$body".toSlice then #[l.replace "$n" (toString n)]
          else (s.splitOn "\n").toArray.map fun t =>
            if t.isEmpty then t else l.replace "$body" t).flatten
        ++ assemble statements none rest

/-- A program under `tests/`, or one that a cases file lists. -/
structure Source where
  name : String
  text : String
  /-- Whether a cases file records that the compiler rejects the program. -/
  rejected : Bool := false

/-- Programs that share their setup, with the text of one program that holds
the statements of them all; a program by itself is its own group. -/
structure Group where
  text : String
  members : Array Source

/-- The files of the programs of several files that `data` lists (#1817),
the content of the cases file `file`. The model reads one file, so each is
checked as a program by itself. -/
def filesGroups (file : System.FilePath) (data : Json) : Except String (Array Group) := do
  let listed ← (← (← data.get "cases").array).mapM fun c => do
    let name ← (← c.get "name").text
    (← (← c.get "files").entries).mapM fun (path, content) => do
      let text ← content.text
      pure { text, members := #[{ name := s!"{file}: {name}/{path}", text }] : Group }
  pure listed.flatten

/-- The programs that the cases file `file` lists: one group for those that
share their setup, and one for each file of those of several files. -/
def casesGroups (file : System.FilePath) : IO (Array Group) := do
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  if (data.get "template").toOption.isNone then
    return ← IO.ofExcept ((filesGroups file data).mapError (s!"{file}: {·}"))
  let name ← IO.ofExcept (data.get "template" >>= Json.text)
  let template ← IO.FS.readFile (file.parent.getD "." / name)
  let lines := (template.dropEnd 1).toString.splitOn "\n"
  unless lines.count "#each" == lines.count "#end" && lines.any (·.trimAscii == "$body".toSlice) do
    throw (IO.userError s!"{file}: its template has an #each with no #end, or no $body")
  let program := fun statements =>
    "\n".intercalate (assemble statements none lines).toList ++ "\n"
  let cases ← IO.ofExcept (data.get "cases" >>= Json.array)
  let listed ← cases.mapM fun c => IO.ofExcept do
    let statements ← (← (← c.get "statements").array).mapM Json.text
    let outcome := (c.get "outcome" >>= Json.text).toOption
    let name ← (← c.get "name").text
    let source : Source :=
      { name := s!"{file}: {name}"
        text := program statements
        rejected := outcome == some "rejected" }
    pure (statements, source)
  pure #[{ text := program (listed.flatMap (·.1)), members := listed.map (·.2) }]

/-- Every program under `tests`: the `.mojo` files, then those that share
their setup and the files of those of several files. -/
def groups (tests : System.FilePath) : IO (Array Group) := do
  let files ← (← mojoFiles tests).mapM fun f => do
    let text ← IO.FS.readFile f
    pure { text, members := #[{ name := f.toString, text }] : Group }
  let cases := (← tests.walkDir).filter (·.toString.endsWith ".cases.json")
  pure (files ++ (← (cases.qsort (·.toString < ·.toString)).flatMapM casesGroups))

/-- `f` of each element of `xs`, computed on every core. -/
def parallelMap {α β : Type} (f : α → β) (xs : Array α) : Array β :=
  (xs.map fun x => Task.spawn fun _ => f x).map Task.get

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
      | .ok prog' =>
        if prog'.canonicalDeinitDecls == prog.canonicalDeinitDecls then none
        else some "its printed text reads as another program"

/-- The fewest programs that the check must find: more than there are without
the cases files of `tests/conformance` and `tests/sweep`, so that a wrong
path cannot pass it by finding none of them. -/
def minimumFiles : Nat := 10500

/-- The programs of the group `g` whose round trip fails, each with the
reason. The parser reads a shared setup once, with the statements of every
program; it reads the programs one by one only when that text does not read
or does not come back. -/
def groupProblems (g : Group) : Array String :=
  if (parseRaw g.text).isOk && (roundTripProblem g.text).isNone then #[]
  else g.members.filterMap fun m => (roundTripProblem m.text).map (s!"{m.name}: {·}")

/-- Checks the round trip on every program under `tests/`, the directory
beside this package, and fails with each one that breaks it. -/
def checkRoundTrips (tests : System.FilePath) : IO Unit := do
  let all ← groups tests
  let found := (all.map (·.members.size)).sum
  if found < minimumFiles then
    throw (IO.userError s!"found {found} programs under {tests}, fewer than {minimumFiles}")
  let problems := (parallelMap groupProblems all).flatten
  unless problems.isEmpty do
    throw (IO.userError (s!"the printer's round trip fails on {problems.size} programs:\n" ++
      "\n".intercalate problems.toList))

open MojoGrimoire.Check MojoGrimoire.Elab

/-- How the program of the text `source` relates to the elaboration
recheck: `none` when the text is not in the subset or its source is not
accepted, `some true` when it is accepted and its elaboration rechecks,
and `some false` with the reason otherwise. A program that the subset's
parser reads is always a source program, so one outside the source grammar
fails too. -/
def recheck (source : String) : Option (Bool × String) :=
  match parseSubset source with
  | .error _ => none
  | .ok prog => match SourceProgram.ofCore? prog with
    | none => some (false, "parsed as a program outside the source grammar")
    | some src => match checkSource src with
      | .error _ => none
      | .ok ir => match checkElaborated ir with
        | .ok () => some (true, "")
        | .error r => some (false, s!"{MojoGrimoire.Driver.CheckError.className r.error} in {r.decl}")

/-- The fewest accepted programs that the recheck must see, so that a
change to the parser or the checker cannot pass it by accepting none. -/
def minimumAccepted : Nat := 2200

/-- Checks that every accepted source program under `tests/` is still
accepted after its elaboration, and fails with each one that is not. It
leaves out the programs that a cases file of `tests/conformance` records as
rejected, since only an accepted program has an elaboration: one that the
model accepts all the same fails `scripts/conformance.py check`, which CI
runs. CI does not run the sweep, so its programs are all read. -/
def checkRechecks (tests : System.FilePath) : IO Unit := do
  let suite := (tests / "conformance").toString
  let files := (← groups tests).flatMap
    (·.members.filter fun m => !(m.rejected && m.name.startsWith suite))
  let mut accepted := 0
  let mut problems : Array String := #[]
  for (file, result) in files.zip (parallelMap (recheck ·.text) files) do
    match result with
    | none => pure ()
    | some (true, _) => accepted := accepted + 1
    | some (false, why) =>
      accepted := accepted + 1
      problems := problems.push s!"{file.name}: {why}"
  if accepted < minimumAccepted then
    throw (IO.userError s!"the elaboration recheck saw {accepted} accepted programs under {tests}, \
      fewer than {minimumAccepted}")
  unless problems.isEmpty do
    throw (IO.userError (s!"{problems.size} accepted programs are rejected after elaboration:\n" ++
      "\n".intercalate problems.toList))

/-- `mojo-grimoire check-suite TESTS`: both checks on the programs under
`TESTS`, and those of generated programs: their properties, their variants, their
rejected mutations, the method spelling of their list copies, and the shrinker.
It fails with what is wrong when one of them does. -/
def main (args : List String) : IO UInt32 := do
  let [tests] := args
    | IO.eprintln "Usage: mojo-grimoire check-suite TESTS"
      return 2
  try
    checkRoundTrips tests
    checkRechecks tests
    Generated.check
    Variants.check
    Mutations.check
    CopyMethods.check
    Shrinking.check
    return 0
  catch e =>
    IO.eprintln e.toString
    return 1

end MojoGrimoireSuite
