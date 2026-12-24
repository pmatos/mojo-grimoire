import MojoGrimoire.Core.System

/-!
What surrounds a run, read from the machine that the model runs on (#1907).

The command line says what a program finds: `--root DIR` gives it the files
below a directory, `--stdin` the standard input of the model, `--env
NAME=TEXT` a variable, and what follows `--` are its arguments. It finds
nothing that the command line does not name. Its threads take turns in order,
or, with `--order N`, in one of the orders that depend on a number. A data race stops
the run; with `--races`, the run notes each on its standard error output and
goes on (#2069). The files are read before the
run, and those that the program changed or made are written back after it.
-/

namespace MojoGrimoire.Driver

open MojoGrimoire.Core

/-- What the command line says that a program finds. -/
structure Surroundings where
  root : Option System.FilePath := none
  stdin : Bool := false
  environment : List (String × String) := []
  arguments : List String := []
  order : ThreadOrder := .inTurn
  onRace : RaceRule := .stop

/-- The variable that `NAME=TEXT` gives, if it is one. -/
def variableOf (text : String) : Option (String × String) :=
  match text.splitOn "=" with
  | x :: v :: rest => if x.isEmpty then none else some (x, "=".intercalate (v :: rest))
  | _ => none

/-- The files and directories below `dir`, which the names `at_` lead to, no
more than so many directories deep. A link to a directory is not followed. -/
def entriesBelow : Nat → System.FilePath → FilePlace → IO (Array (FilePlace × ByteArray) × List FilePlace)
  | 0, dir, _ => throw (IO.userError s!"{dir} has too many directories one in the other")
  | n + 1, dir, at_ => do
    let mut files := #[]
    let mut directories := []
    for e in ← dir.readDir do
      let here := at_ ++ [e.fileName]
      match (← e.path.symlinkMetadata).type with
      | .dir =>
        let (fs, ds) ← entriesBelow n e.path here
        files := files ++ fs
        directories := here :: ds ++ directories
      | .file => files := files.push (here, ← IO.FS.readBinFile e.path)
      | _ =>
        if (← e.path.pathExists) && !(← e.path.isDir) then
          files := files.push (here, ← IO.FS.readBinFile e.path)
    return (files, directories)

/-- Reads what the program named `program` finds. -/
def Surroundings.load (s : Surroundings) (program : String) : IO MojoGrimoire.Core.System := do
  let (files, directories) ← match s.root with
    | some dir => entriesBelow 200 dir []
    | none => pure (#[], [])
  let input ← if s.stdin then (← IO.getStdin).readBinToEnd else pure .empty
  return { arguments := program :: s.arguments, environment := s.environment, files, directories, input,
           order := s.order, onRace := s.onRace }

/-- Writes back what a run changed: the files that differ between `before` and
`after`, which has those of `before` first, and the new directories. What it
removed is removed, and what it wrote to the standard error output follows. The
links that it made and its files in the directory for temporary files are only
in the model. -/
def Surroundings.save (s : Surroundings) (before after : MojoGrimoire.Core.System) : IO Unit := do
  for text in after.errorOutput do IO.eprint text
  let some root := s.root | return
  let place (p : FilePlace) : System.FilePath := p.foldl (fun (dir : System.FilePath) (x : String) => dir / x) root
  let inRoot (p : FilePlace) := !p.isEmpty && p.head? != some temporaryRoot
  for (p, _) in before.files do
    unless after.files.any (·.1 == p) || (after.names.lookup p).isSome do IO.FS.removeFile (place p)
  for p in before.directories.mergeSort (·.length ≥ ·.length) do
    unless after.directories.contains p do IO.FS.removeDir (place p)
  for p in after.directories do
    unless before.directories.contains p || !inRoot p do IO.FS.createDirAll (place p)
  for h : i in [0:after.files.size] do
    let (p, bytes) := after.files[i]
    for q in p :: (after.names.filter (·.2 == i)).map (·.1) do
      unless !inRoot q || before.files[i]?.any (· == (q, bytes)) do IO.FS.writeBinFile (place q) bytes

end MojoGrimoire.Driver
