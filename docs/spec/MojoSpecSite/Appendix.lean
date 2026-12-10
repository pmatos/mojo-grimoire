import VersoManual

/-!
The entries of Appendix A, one Markdown file each
(`docs/decisions/spec.md#appendix-a`). A chapter of the appendix, such as
`MojoSpec/Chapters/Errors.lean`, ends in `{appendixEntries}`, which renders
the files `*.md` of the directory named as the chapter, beside it, such as
`MojoSpec/Chapters/Errors/`. Each file is one entry, a section whose title
is the file's one `# ` heading. A file `X.md` that groups entries has its
entries in the directory `X/` beside it, each under its one `## ` heading.

One file per entry keeps apart the PRs that fix or file different gaps:
each adds or deletes its own file, so two of them never change the same
lines and never conflict when they merge.

The files are rendered in the order of their names, comparing a leading
number by its value, so that `93-….md` comes before `126-….md`, and a name
with no leading number after every name with one. An entry's file is named
by the first issue it links, or for a compiler bug by its decision-log
entry, then by its title.

Lake rebuilds the chapters when a file under `MojoSpec/Chapters/` changes:
`docs/spec/lakefile.toml` gives the `MojoSpec` library that directory as an
input.
-/

open Lean Elab
open Verso Doc Elab
open Verso.Genre Manual
open PartElabM

namespace MojoSpecSite

/-- The digits that `name` starts with, as a number, if there are any, and the rest of it. -/
def leadingNumber (name : String) : Option Nat × String :=
  let cs := name.toList
  let digits := cs.takeWhile Char.isDigit
  let text (l : List Char) := l.foldl String.push ""
  ((text digits).toNat?, text (cs.drop digits.length))

/-- Whether the entry file `a` comes before `b`. -/
def entryBefore (a b : String) : Bool :=
  match leadingNumber a, leadingNumber b with
  | (some m, ra), (some n, rb) => m < n || (m == n && ra < rb)
  | (some _, _), (none, _) => true
  | (none, _), (some _, _) => false
  | (none, _), (none, _) => a < b

/-- The entry files of the directory `dir`, in order: its files `*.md`, by name. -/
def entryFiles (dir : System.FilePath) : IO (Array String) := do
  unless ← dir.isDir do return #[]
  let names := (← dir.readDir).filterMap fun e =>
    if e.path.extension == some "md" then some e.fileName else none
  return names.qsort entryBefore

/--
The problem with the Markdown blocks `blocks` of an entry file whose
entries have headings of level `level`, if there is one: they must start
with such a heading and hold no other heading of that level or above.
-/
def entryProblem (blocks : Array MD4Lean.Block) (level : Nat) : Option String :=
  let isHeading (b : MD4Lean.Block) (ok : Nat → Bool) :=
    match b with
    | .header l _ => ok l
    | _ => false
  match blocks[0]? with
  | some b =>
    if !isHeading b (· == level) then
      some s!"does not start with a heading of level {level}"
    else if (blocks.extract 1 blocks.size).any (isHeading · (· ≤ level)) then
      some s!"has a second heading of level {level} or above: one file is one entry"
    else none
  | none => some "is empty"

/--
Renders the entry files of `dir` at heading level `level`, after the
sections that `levels` lists, and returns the sections still open.
-/
partial def addEntries (dir : System.FilePath) (level : Nat) (levels : Verso.Markdown.HeaderMapping) :
    PartElabM Verso.Markdown.HeaderMapping := do
  let mut levels := levels
  for file in ← entryFiles dir do
    let path := dir / file
    let some md := MD4Lean.parse (← IO.FS.readFile path)
      | throwError "{path} is not Markdown that MD4Lean can read"
    if let some problem := entryProblem md.blocks level then
      throwError "{path} {problem}"
    for block in md.blocks do
      levels ← Verso.Genre.Manual.Markdown.addPartFromMarkdown block levels
    levels ← addEntries (path.withExtension "") (level + 1) levels
  return levels

/--
`{appendixEntries}`, the last thing in a chapter of Appendix A: renders,
as its sections, the entry files of the directory named as the chapter's
file.
-/
@[part_command Lean.Doc.Parser.Block.command]
def appendixEntries : PartCommand
  | .command v => do
    unless v.name.getId == `appendixEntries do throwUnsupportedSyntax
    unless v.args.isEmpty do throwError "\{appendixEntries} takes no arguments"
    let dir := (System.FilePath.mk (← getFileName)).withExtension ""
    discard <| addEntries dir 1 []
  | _ => throwUnsupportedSyntax

end MojoSpecSite
