import MojoGrimoire.Parse.ImportForms

/-!
The files of a program (#1817).

A program is a file and what it imports. Its root is the nearest directory
at or above that of its main file that has no `__init__.mojo`. From there, a
file `a.mojo` is the module `a`, and a directory `p` the package `p`, with
the file `p/m.mojo` as its module `p.m`, to any depth. A directory with an
`__init__.mojo` comes before a file of the same name, and that before a
directory without one. The first one found is the only one, so `a.b` is
nothing when `a.mojo` stands beside `a/b.mojo`.

A name that starts with dots is looked for from the package that holds the
file, and any other from the root, whichever file writes it. A file that is
in no package has no such names, and neither has the program's main file,
even inside a package.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What stands at a path below the root: a file, with its text, or a
directory. -/
inductive FileNode where
  | file (source : String)
  | directory

/-- The files of a program: what stands at each path below the root, and the
path of the main file, each as its parts, the last without `.mojo`. A
package's `__init__.mojo` is the file `__init__` in its directory. -/
structure ModuleFiles where
  nodes : List (List Name × FileNode)
  main : List Name

/-- The part that names the file of a package itself. -/
def initPart : Name := "__init__"

/-- A module that a path leads to: a file, with its path and its text; or a
directory that has no `__init__.mojo`, which declares nothing. -/
structure FoundModule where
  path : List Name
  file : List Name
  source : String
  package : Bool

/-- The text of the file at the path `path`, if there is one. -/
def ModuleFiles.text (fs : ModuleFiles) (path : List Name) : Option String :=
  fs.nodes.findSome? fun
    | (p, .file source) => if p == path then some source else none
    | _ => none

/-- Whether a directory stands at the path `path`. -/
def ModuleFiles.isDirectory (fs : ModuleFiles) (path : List Name) : Bool :=
  fs.nodes.any fun
    | (p, .directory) => p == path
    | _ => false

/-- The module at the path `path` from the root, if there is one: the
package with an `__init__.mojo`, then the file, then the directory. -/
def ModuleFiles.find (fs : ModuleFiles) (path : List Name) : Option FoundModule :=
  let init := path ++ [initPart]
  ((fs.text init).map (⟨path, init, ·, true⟩)) <|>
    ((fs.text path).map (⟨path, path, ·, false⟩)) <|>
    if fs.isDirectory path then some ⟨path, path ++ [""], "", true⟩ else none

/-- The path of the module that the file `file` is: its own, or for an
`__init__.mojo` that of its directory. -/
def modulePathOf (file : List Name) : List Name :=
  if file.getLast? == some initPart || file.getLast? == some "" then file.dropLast else file

/-- The path from which the name of a module that `file` writes with `dots`
dots in front goes on, or what is wrong with the dots. -/
def relativeBase (fs : ModuleFiles) (file : List Name) (dots : Nat) : Except String (List Name) :=
  let package := if file == fs.main then [] else file.dropLast
  if dots == 0 then pure []
  else if package.isEmpty then throw "cannot import relative to a top-level package"
  else if dots > package.length then throw "attempted relative import with no known parent package"
  else pure (package.take (package.length - (dots - 1)))

/-- How messages write the module at the path `path`. -/
def showPath (path : List Name) : String := ".".intercalate path

/-- How messages write the file at the path `file`. -/
def showFile (file : List Name) : String := "/".intercalate file ++ ".mojo"

end MojoGrimoire.Parse
