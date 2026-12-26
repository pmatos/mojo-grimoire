import MojoGrimoire.Core.Directories
import MojoGrimoire.Core.Philox

/-!
Links, what the system says about a file, the working directory, and the names
of temporary files (#2048).

A *link* is a name that holds a path. A path that goes through it goes on from
there, whether or not something is there when the link is made. A file can also
have several names, which are equal: it is gone when it has none left.
-/

namespace MojoGrimoire.Core

/-- The way to a new name `path`, which nothing has yet. It is not that of a
directory, so no `/` may follow it. -/
def System.newName (s : System) (path : String) : Answer FilePlace := do
  let p ← s.resolve (if (withoutSlashes path).isEmpty then path else withoutSlashes path) false
  if s.entry p != .missing then .failed .alreadyThere
  if path.endsWith "/" then .failed .noSuchFile
  if inRoot p then .outside "a new name in the root of the file system"
  return p

/-- Makes the link `path`, which holds the path `target`. -/
def System.makeLink (s : System) (target path : String) : Answer System := do
  if target.isEmpty then .failed .noSuchFile
  let p ← s.newName path
  .done { s with links := (p, target) :: s.links }

/-- Gives the file `path` the further name `other`. -/
def System.addName (s : System) (path other : String) : Answer System := do
  let p ← s.resolve path false
  let found := s.entry p
  if found == .missing then .failed .noSuchFile
  let q ← s.newName other
  match found with
  | .file i => .done { s with names := (q, i) :: s.names }
  | .link _ => .outside "a second name of a link"
  | .device _ => .outside "a second name of a device"
  | _ => .failed .notPermitted

/-- What the system says about a file: its kind and the rights to it as one
number, and its size and how many names it has, which for a directory depend on
the disk. -/
structure FileStatus where
  mode : Nat
  size : Option Nat := none
  names : Option Nat := none
  deriving DecidableEq, Repr

/-- What the system says about what `path` leads to. If that is a link, it is
about the link itself unless `last` holds. -/
def System.status (s : System) (path : String) (last : Bool) : Answer FileStatus := do
  let p ← s.resolve path last
  match s.entry p with
  | .missing => .failed .noSuchFile
  | .file i => .done ⟨0o100644, some (s.contents (.file i)).size, some (1 + s.names.countP (·.2 == i))⟩
  | .link target => .done ⟨0o120777, some target.utf8ByteSize, some 1⟩
  | .device .null => .done ⟨0o020666, some 0, some 1⟩
  | .device _ => .outside "what the system says about standard input"
  | .directory =>
    if inRoot p then .outside "what the system says about the root of the file system" else
    if p == [temporaryRoot] then .outside "the rights to the directory for temporary files"
    else .done { mode := 0o40000 + (s.rights.lookup p).getD (directoryRights usualRights) }

/-- The path from the root of the file system to `p`. -/
def System.absolute (s : System) (p : FilePlace) : String :=
  "/".intercalate (if p == [rootName] then ["", ""] else if inRoot p then "" :: p.tail
    else if p.head? == some temporaryRoot then p else s.home :: p)

/-- The path from the root to what `path` leads to, which must be there. -/
def System.realPath (s : System) (path : String) : Answer String := do
  if !path.isEmpty && (withoutSlashes path).isEmpty then return "/"
  let p ← s.resolve path
  if s.entry p == .missing then .failed .noSuchFile
  if s.entry p == .device .input then .outside "the path of standard input"
  return s.absolute p

/-- Makes the directory `path` the working directory. -/
def System.changeDirectory (s : System) (path : String) : Answer System := do
  let p ← s.resolve path
  match s.entry p with
  | .missing => .failed .noSuchFile
  | .directory => .done { s with current := p }
  | _ => .failed .notADirectory

/-- Removes the directory `path` with all that is in it: links themselves, and
not what they lead to. -/
def System.removeTree (s : System) (path : String) : Answer System := do
  let p ← s.resolveName path
  match s.entry p with
  | .missing => .failed .noSuchFile
  | .file _ | .link _ | .device _ => .failed .notADirectory
  | .directory =>
    if outermost p || inRoot p || p.isPrefixOf s.current then .outside "the removal of the working directory"
    let inside := (s.files.toList.map (·.1) ++ s.names.map (·.1) ++ s.links.map (·.1)).filter p.isPrefixOf
    .done ((inside.foldl (·.removeName ·) s).dropDirectories (s.directories.filter p.isPrefixOf))

/-- The characters in the names of temporary files. -/
def temporaryCharacters : String := "abcdefghijklmnopqrstuvwxyz0123456789_"

/-- The next number from 0 up to `n`, which is not included, for an `n` far
below 2 to the power of 64. The least draws, no more than `fuel` in a row, are
thrown away, so that each result is as likely as another. -/
def SharedRandom.below (n : Nat) : Nat → SharedRandom → Nat × SharedRandom
  | 0, r => (0, r)
  | fuel + 1, r =>
    let (v, r) := r.next
    if v.toNat < 2 ^ 64 % n then r.below n fuel else (v.toNat % n, r)

/-- `count` random characters of the name of a temporary file. -/
def SharedRandom.name : (count : Nat) → SharedRandom → String × SharedRandom
  | 0, r => ("", r)
  | count + 1, r =>
    let (i, r) := r.below temporaryCharacters.length 64
    let (rest, r) := r.name count
    (String.singleton (temporaryCharacters.toList.getD i '_') ++ rest, r)

end MojoGrimoire.Core
