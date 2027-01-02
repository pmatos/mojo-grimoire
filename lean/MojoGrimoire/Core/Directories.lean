import MojoGrimoire.Core.OpenFiles

/-!
Removing files, and making, removing and listing directories (#1821), as
Linux does.
-/

namespace MojoGrimoire.Core

/-- The path `path` without the `/` at its end. -/
def withoutSlashes (path : String) : String := (path.dropEndWhile (· == '/')).toString

/-- The way to what the last name of the path `path` stands for, which may be a
link. A `/` after a link asks for a directory, which a link is not. -/
def System.resolveName (s : System) (path : String) : Answer FilePlace := do
  if path.endsWith "/" then
    if let .done p := s.resolve (withoutSlashes path) false then
      if s.entry p matches .link _ then .failed .notADirectory
  s.resolve path false

/-- What is left when the name at `p`, of a file or a link, is removed. A file
stays as long as it has another name, and what is open on it stays too. -/
def System.removeName (s : System) (p : FilePlace) : System :=
  let others := s.names.filter (·.1 != p)
  match s.files.findIdx? (·.1 == p) with
  | none => { s with names := others, links := s.links.filter (·.1 != p) }
  | some i =>
    let next := ((others.find? (·.2 == i)).map (·.1)).getD []
    { s with files := s.files.modify i fun (_, bytes) => (next, bytes), names := others.filter (·.1 != next) }

/-- Removes the file that `path` names. Its open files keep what it holds. Of a
link, that is the link. -/
def System.removeFile (s : System) (path : String) : Answer System := do
  let p ← s.resolveName path
  match s.entry p with
  | .missing => .failed .noSuchFile
  | .directory => .failed .isADirectory
  | .device _ => .outside "the removal of a device"
  | .file _ | .link _ => .done (s.removeName p)

/-- The rights to a directory that is made with the rights `mode`: others than
its owner may not write to it. -/
def directoryRights (mode : Nat) : Nat := mode &&& 0o1755

/-- The usual rights to a directory. -/
def usualRights : Nat := 0o777

/-- Makes the directory `path` in one that is there, with the rights `mode`. -/
def System.makeDirectory (s : System) (path : String) (mode : Nat := usualRights) : Answer System := do
  let p ← s.resolve (if withoutSlashes path == "" then path else withoutSlashes path) false
  match s.entry p with
  | .missing =>
    if inRoot p then .outside "a new name in the root of the file system" else
    .done { s with
      directories := p :: s.directories
      rights := if directoryRights mode == directoryRights usualRights then s.rights
        else (p, directoryRights mode) :: s.rights }
  | _ => .failed .alreadyThere

/-- The names in the directory at `p`, those of files first. -/
def System.namesIn (s : System) (p : FilePlace) : List String :=
  (s.files.toList.map (·.1) ++ s.names.map (·.1) ++ s.links.map (·.1) ++ s.directories).filterMap fun q =>
    if q.dropLast == p then q.getLast? else none

/-- What is left when the directories at `ps` are removed. -/
def System.dropDirectories (s : System) (ps : List FilePlace) : System :=
  { s with
    directories := s.directories.filter (!ps.contains ·)
    rights := s.rights.filter (!ps.contains ·.1) }

/-- Removes the directory `path`, which must be empty. A last name `.` is none
that can be removed. -/
def System.removeDirectory (s : System) (path : String) : Answer System := do
  let p ← s.resolveName path
  match s.entry p with
  | .missing => .failed .noSuchFile
  | .file _ | .link _ | .device _ => .failed .notADirectory
  | .directory =>
    let last := ((withoutSlashes path).splitOn "/").getLast?
    if last == some "." then .failed .invalidArgument
    else if inRoot p then .outside "the removal of a directory in the root of the file system"
    else if last == some ".." || !(s.namesIn p).isEmpty then .failed .notEmpty
    else if outermost p || p.isPrefixOf s.current then .outside "the removal of the working directory"
    else .done (s.dropDirectories [p])

/-- The names in the directory `path`. The order of two or more is that of the
disk, which nothing here says. -/
def System.listDirectory (s : System) (path : String) : Answer (List String) := do
  let p ← s.resolve path
  match s.entry p with
  | .missing => .failed .noSuchFile
  | .file _ | .link _ | .device _ => .failed .notADirectory
  | .directory =>
    if inRoot p then .outside "the names in the root of the file system" else
    if p == [temporaryRoot] then .outside "the names in the directory for temporary files" else
    match s.namesIn p with
    | [] => .done []
    | [x] => .done [x]
    | _ => .outside "the order of the names in a directory"

/-- The number of bytes in the file `path`. -/
def System.fileSize (s : System) (path : String) : Answer Nat := do
  let p ← s.resolve path
  match s.entry p with
  | .missing => .failed .noSuchFile
  | .directory => .outside "the size of a directory"
  | .link target => .done target.utf8ByteSize
  | .device _ => .done 0
  | .file i => .done (s.contents (.file i)).size

end MojoGrimoire.Core
