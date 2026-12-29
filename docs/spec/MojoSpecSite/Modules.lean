import MojoSpecSite.Sources

/-!
Every module under `lean/MojoGrimoire` that defines part of the language
must be a section of the document, so a new module cannot be left out of
the spec (`docs/decisions/spec.md#module-docs-and-every-module`). The
check compares the files under `lean/MojoGrimoire` with the sections that
`docs/spec/MojoSpec.lean` includes, and those of each chapter that it
includes as a document of its own, such as `MojoSpec.Chapters.Execution`.

The spec describes the language, not the software that implements it. The
modules in `implementationModules` are machinery of the implementation, and
the spec leaves them out; their Lean doc comments document them.
-/

namespace MojoSpecSite

/--
The modules of `lean/MojoGrimoire` that the spec does not render, because
they implement the model rather than define the language. An entry stands
for the module of its name and for every module below it, so a new module of
the driver or of the printer needs no entry. The driver is the command line,
its reading of files and of what surrounds a run; the storage of a list's
elements behaves as the sequence of them; the parser's monad carries its
state; and the printer writes a program back as Mojo source. The human ruled
on 2026-12-03 that the spec documents only the language, and that the printer
is such a module.

One entry per line, in the order of the alphabet, so that two pull requests
that each add one seldom change the same place.
-/
def implementationModules : Array String := #[
  "MojoGrimoire.Check.Quick",
  "MojoGrimoire.Core.Quick",
  "MojoGrimoire.Driver",
  "MojoGrimoire.Elab.Quick.LastMoves",
  "MojoGrimoire.Interp.BlockTree",
  "MojoGrimoire.Interp.Storage",
  "MojoGrimoire.Parse.Growth",
  "MojoGrimoire.Parse.Monad",
  "MojoGrimoire.Parse.NeededRounds",
  "MojoGrimoire.Print"
]

/-- Whether `entry`, of a list such as `implementationModules`, stands for
the module `module`: it names it, or a module above it. -/
def covers (entry module : String) : Bool :=
  module == entry || module.startsWith (entry ++ ".")

/-- The module of the file `path`, relative to the repository, such as `lean/MojoGrimoire/Core/Ops.lean`. -/
def moduleOfPath (path : String) : String :=
  (".".intercalate ((path.splitOn "/").drop 1)).replace ".lean" ""

/-- The modules that the document `text` includes, each named by an include command at the start of a line. -/
def includedModules (text : String) : Array String :=
  (text.splitOn "\n").toArray.filterMap fun line =>
    let tokens := line.splitOn " "
    if tokens.head? == some "{includeReadable" || tokens.head? == some "{includeLiterate" then
      tokens.find? (·.startsWith "MojoGrimoire.")
    else none

/-- The documents that the document `text` includes as chapters, each by an
`{include N Doc}` command at the start of a line. -/
def includedDocs (text : String) : Array String :=
  (text.splitOn "\n").toArray.filterMap fun line =>
    match line.splitOn " " with
    | ["{include", _, doc] => if doc.endsWith "}" then some (doc.dropEnd 1).toString else none
    | _ => none

/-- The path of the document module `doc`, relative to `docs/spec`. -/
def docPath (doc : String) : System.FilePath :=
  ("/".intercalate (doc.splitOn ".")) ++ ".lean"

/--
One message per problem with the modules of `files`, paths relative to the
repository, that the document `text` includes, given the entries `left` for
the modules that it leaves out: a module of the language it does not include,
a module it leaves out but includes, and an entry that stands for no module.
-/
def moduleErrors (files : Array String) (left : Array String) (text : String) : Array String :=
  let included := includedModules text
  let modules := files.map moduleOfPath
  let isLeft (m : String) := left.any (covers · m)
  let missing := (modules.filter fun m => !included.contains m && !isLeft m).map fun m =>
    s!"{m} is under lean/MojoGrimoire, but docs/spec/MojoSpec.lean does not include it: add a section for it in the chapter of its area, such as docs/spec/MojoSpec/Validation.lean, with includeReadable, or with includeLiterate if it declares nothing"
  let shown := (included.filter isLeft).map fun m =>
    s!"{m} implements the model, and the spec leaves it out (MojoSpecSite.implementationModules), but docs/spec/MojoSpec.lean includes it: remove its section, or remove it from implementationModules"
  let gone := (left.filter fun e => !modules.any (covers e ·)).map fun m =>
    s!"{m} is in MojoSpecSite.implementationModules, but no module of that name, nor below it, is under lean/MojoGrimoire: remove it from the list"
  missing ++ shown ++ gone

/-- `moduleErrors` for the repository at `root` and its document. -/
def checkModules (root : System.FilePath) : IO (Array String) := do
  let files ← filesUnder root "lean/MojoGrimoire" (fun _ => false) (·.endsWith ".lean")
  let main ← IO.FS.readFile (root / "docs/spec/MojoSpec.lean")
  let mut text := main
  for doc in includedDocs main do
    text := text ++ "\n" ++ (← IO.FS.readFile (root / "docs/spec" / docPath doc))
  return moduleErrors (files.qsort (· < ·)) implementationModules text

end MojoSpecSite
