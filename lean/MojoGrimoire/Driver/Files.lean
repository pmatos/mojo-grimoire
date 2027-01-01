import MojoGrimoire.Parse.JoinedFiles
import MojoGrimoire.Parse.OwnNames

/-!
The files of a program on disk (#1817): the driver reads the main file and
every file that an import in one of them may name, so that the rest of the
model works on the texts alone (`MojoGrimoire.Parse.ModuleFiles`).
-/

namespace MojoGrimoire.Driver

open MojoGrimoire.Core MojoGrimoire.Parse

/-- Whether the file of the text `source` imports anything but the names of the
library that the model has, each under its own name, at file scope and not
after a struct of that name, where the file gives no constant that name: its
program is then one of several files. So is one with an extension (#2503). One that declares a name again is read
like these (`needsOwnNames`), and so is one that uses an extension of
`std.testing.prop` and declares the name of what that makes. -/
def importsFiles (source : String) : Bool :=
  let text := fileItems source
  let written := (lexAll source).tokens.filter fun t => t.tok == .ident "import"
  let structs := text.items.filterMap fun i => match i.form with
    | .declares .struct x => some (x, i.line)
    | _ => none
  let known := text.items.filter fun i => match i.form with
    | .imports (.names m ns) => m.dots == 0 && ns.all fun (n, k) =>
      k.isNone && ((importable.lookup (showPath m.parts)).getD []).contains n &&
        !text.items.any (·.form == .declares .constant n) &&
        !structs.any fun (x, line) => x == n && line < i.line
    | _ => false
  known.length < written.length || needsOwnNames text || text.items.any (·.form matches .extends _) ||
    text.items.any (match ·.form with
      | .declares _ x => strategyTypes.contains x
      | _ => false) && namesStrategies [source]

/-- The paths at which something may stand that the imports of a file name,
wherever they stand in its text `source`: each package on the way to a
module, the module, and for a `from` import what each name would be as a
module. A line that is no import gives none. -/
def importedPaths (fs : ModuleFiles) (file : List Name) (source : String) : List (List Name) :=
  go true (lexAll source).tokens
where
  /-- The paths of the imports in the tokens, given whether a statement may
  start here. -/
  go (start : Bool) : List Token → List (List Name)
    | [] => []
    | t :: ts =>
      let next := match t.tok with
        | .newline | .indent _ | .dedent | .sym ";" | .sym ":" => true
        | _ => false
      if start && (t.tok == .ident "import" || t.tok == .ident "from") then
        match (importForm 1000).run { toks := t :: ts, lines := [], bodies := [] } with
        | .ok (form, _) => ofForm form ++ go next ts
        | .error _ => go next ts
      else go next ts
  /-- The paths of one import. -/
  ofForm : ImportForm → List (List Name)
    | .modules ms => ms.flatMap fun (m, _) => ofPath m []
    | .names m ns => ofPath m (ns.map (·.1))
    | .star m => ofPath m []
  /-- The module that `m` names, the packages on the way to it, and the
  modules `inside` it. -/
  ofPath (m : ModulePath) (inside : List Name) : List (List Name) :=
    match relativeBase fs file m.dots with
    | .error _ => []
    | .ok base =>
      let whole := base ++ m.parts
      (List.range (m.parts.length + 1)).map (fun k => base ++ m.parts.take k) ++ inside.map (whole ++ [·])

/-- The root of the program whose main file is in the directory `dir`, the
nearest directory at or above it with no `__init__.mojo`, and the path from
the root to `dir`. -/
def rootOf : Nat → System.FilePath → List Name → IO (System.FilePath × List Name)
  | 0, dir, below => pure (dir, below)
  | n + 1, dir, below => do
    unless ← (dir / "__init__.mojo").pathExists do return (dir, below)
    match dir.parent, dir.fileName with
    | some up, some name => rootOf n up (name :: below)
    | _, _ => return (dir, below)

/-- What stands at the path `path` below `root`. -/
def nodesAt (root : System.FilePath) (path : List Name) : IO (List (List Name × FileNode)) := do
  if path.isEmpty then return []
  let base := path.foldl (· / ·) root
  let mut nodes := []
  let file := base.toString ++ ".mojo"
  if ← System.FilePath.pathExists file then nodes := (path, .file (← IO.FS.readFile file)) :: nodes
  if ← base.isDir then
    nodes := (path, .directory) :: nodes
    let init := base / "__init__.mojo"
    if ← init.pathExists then nodes := (path ++ [initPart], .file (← IO.FS.readFile init)) :: nodes
  return nodes

/-- Reads the files that the program of the main file `file`, with the text
`source`, may import, each once. -/
def loadFiles (file : System.FilePath) (source : String) : IO ModuleFiles := do
  let dir ← IO.FS.realPath (file.parent.getD ".")
  let (root, below) ← rootOf 1000 dir []
  let main := below ++ [file.fileStem.getD ""]
  let mut files : ModuleFiles := ⟨[(main, .file source)], main⟩
  let mut waiting : List (List Name × String) := [(main, source)]
  let mut tried : Std.HashSet (List Name) := {}
  for _ in List.range 100000 do
    let (path, text) :: rest := waiting | break
    waiting := rest
    for p in importedPaths files path text do
      unless tried.contains p do
        tried := tried.insert p
        for (q, node) in ← nodesAt root p do
          unless files.nodes.any fun (q', node') => q' == q && match node, node' with
              | .file _, .file _ | .directory, .directory => true
              | _, _ => false do
            files := { files with nodes := files.nodes ++ [(q, node)] }
            if let .file text := node then waiting := waiting ++ [(q, text)]
  return files

end MojoGrimoire.Driver
